"""Optional cap-21 search using the shared crossing price generator."""
import argparse
from pathlib import Path
from replay import DEFAULT
from Cap20Research.search import search

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    search(parser.parse_args().destination, cap=21, order=179, archive=DEFAULT)
