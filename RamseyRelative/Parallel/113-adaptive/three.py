"""Three-label example. Run python -B three.py."""
from threshold import verify

if __name__ == "__main__":
    verify(3, (7, (1,2), 4, 14), ((0,), (1,5)), (5, (1,), 2, 5))
