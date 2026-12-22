"""Replay and render the colourable case at exactly twenty-five highs."""

from Order67G11TriangleSeven import seven_rows
from Order67G11TwentyFiveVerify import (
    NAMESPACE, base_text, local_maxima, replay, system_text, verify_population,
)


CAPS = {"COL0": (326, 78), "COL1": (327, 115), "COL2": (328, 0)}


def verify(o):
    e, cap = CAPS[o["group"]]
    assert o["scale"] == o["weight"] > 0
    assert o["required"] == 12*o["weight"]*e
    assert cap or o["square"] == 0
    for key in ("odd", "tri", "colour", "energy", "excess", "mass", "short",
                "core", "miss", "outside"):
        assert o[key] == 0
    floors = seven_rows()[12]
    floors[57:59] = [240, 252]
    counts = local_maxima(o, floors)
    return counts, verify_population(o, cap*o["square"])


def data_text(certs):
    ns = NAMESPACE + ".Colour"
    lines = ["import Order67G11TwentyFiveColourScan", "",
             "/-! Regenerate with python Order67G11TwentyFiveColour.py --write. -/",
             f"namespace {ns}", "open Band", "set_option maxRecDepth 180000", ""]
    for j, o in enumerate(certs):
        e, _ = CAPS[o["group"]]
        lines += [f'-- Floor {e}, X from {o["xlo"]} to {o["xhi"]}.',
                  f"namespace C{j}", system_text(o, identical_prices=True),
                  f'def cert : Offer := ⟨{base_text(o)}, rebate, {o["weight"]}, {o["square"]}⟩',
                  f"end C{j}", ""]
    return "\n".join(lines + [f"end {ns}", ""])


if __name__ == "__main__":
    replay("Order67G11TwentyFiveColour.json", CAPS, verify, {
        "Order67G11TwentyFiveColourData.lean": data_text,
    })
