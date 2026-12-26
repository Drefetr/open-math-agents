"""Independent integer replay of the cap-21 prices at order 179."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Cap20Research.replay import Domain, verify_prices

DEFAULT = Path(__file__).with_name("prices179.json")

if __name__ == "__main__":
    verify_prices(Domain(21, 179), DEFAULT, ((52, 12880, 476560), (80, 37, -23, 21, 29392)))
