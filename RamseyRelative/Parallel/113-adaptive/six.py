"""Six-label example. Run python -B six.py."""
from threshold import verify

if __name__ == "__main__":
    verify(6, (34, (6,7,8,10,12,13), 16, 6460),
           ((7,21,22,24,26), (0,)), (28, (7,12,13), 8, 210))
