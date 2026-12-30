"""Five-label example. Run python -B five.py."""
from threshold import verify

if __name__ == "__main__":
    verify(5, (22, (5,6,8,9,10), 10, 363), ((0,4), (9,12,16)), (13, (4,6), 4, 39))
