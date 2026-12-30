"""Four-label example. Run python -B four.py."""
from threshold import verify

if __name__ == "__main__":
    verify(4, (16, (1,2,4,7), 8, 148), ((0,3), (1,4)), (12, (2,3), 4, 18))
