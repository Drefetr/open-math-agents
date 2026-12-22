"""Recover the exact filtered byte stream directly from the generated Lean source."""
from hashlib import sha256
from pathlib import Path
import re
import sys
from Generate import COUNTS, FILTERED

HERE = Path(__file__).resolve().parent


def number(expr):
    # Grammar from literal(). No Python evaluation of input source.
    parts = iter(re.findall(r"0x[0-9a-f]+|[0-9]+|<<<|\S", expr))

    def read():
        op = next(parts)
        if op.startswith("0x"):
            return int(op, 16)
        if (op, next(parts)) != ("(", "("):
            raise ValueError("expected shift")
        upper = read()
        if next(parts) != "<<<":
            raise ValueError("expected <<<")
        shift = int(next(parts))
        if not 0 < shift < 100000 or (next(parts), next(parts)) != (")", "+"):
            raise ValueError("bad shift")
        lower = read()
        if lower.bit_length() > shift or next(parts) != ")":
            raise ValueError("overflow or bad sum")
        return (upper << shift) + lower

    result = read()
    if next(parts, None) is not None:
        raise ValueError("trailing input")
    return result


def lines(root=HERE):
    for d, count in COUNTS.items():
        text = (root / f"Rows{d}.lean").read_text(encoding="utf8")
        table = re.search(rf"def deck{d} : Deck := ⟨{d}, (\d+),\s*([^⟩]+)⟩", text)
        size = int(table[1])
        bits = number(table[2])
        tokens = []
        for _ in range(size):
            tokens.append((bits & ((1 << 72) - 1)) >> 40)
            bits >>= 72
        if bits:
            raise ValueError("unused dictionary bits")
        blocks = {name: (int(n), number(x)) for name, n, x in re.findall(
            rf"def (block{d}_\d+) : Block := ⟨(\d+),\s*([^⟩]+)⟩", text)}
        order = re.search(rf"def blocks{d} : List Block := \[([^\]]+)\]", text)[1]
        total = 0
        for name in order.split(","):
            n, encoded = blocks.pop(name.strip())
            for _ in range(n):
                ts = [d]
                for _ in range(d):
                    ts.append(tokens[encoded & 4095])
                    encoded >>= 12
                total += 1
                yield (" ".join(map(str, ts)) + " \n").encode("ascii")
            if encoded:
                raise ValueError("unused row bits")
        if blocks or total != count:
            raise ValueError(f"incomplete degree {d}")


def recover(path):
    h = sha256()
    with path.open("xb") as f:
        for line in lines():
            f.write(line)
            h.update(line)
    if h.hexdigest() != FILTERED:
        raise ValueError("reconstructed bytes differ")
    print(h.hexdigest(), path)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: Decode.py NEW_PRIVATE_FILE")
    recover(Path(sys.argv[1]))
