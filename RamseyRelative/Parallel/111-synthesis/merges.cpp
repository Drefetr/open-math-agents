// All splits, independent of the short list in width.py. Only the two
// prepared children may receive the extra unit in the double merge.
#include <algorithm>
#include <iostream>
#include <vector>

int main() {
    constexpr int N = 26004;
    std::vector<int> ordinary{0,2,5,8,13,17,22,27,35,39,45,52,60,66,73,81,
        91,97,105,0,121,0,0,150,159,0,176,0,193,200,210,220};
    ordinary.resize(N+1);
    std::vector<int> frame(N+1);
    for (int r=4; r<=N; ++r) {
        int best=ordinary[r-1]+4;
        for (int i=1; i<=r/2; ++i) {
            const int j=r-i;
            if (j>=3) best=std::max(best, ordinary[i]+ordinary[j]+i+1);
            if (i>=4) best=std::max(best, frame[i]+frame[j]+i+2);
            if (i>=3 && j>i)
                ordinary[r]=std::max(ordinary[r],ordinary[i]+ordinary[j-1]+i+6);
        }
        frame[r]=best;
        ordinary[r]=std::max(ordinary[r],best);
        if (r>=6) ordinary[r]=std::max(ordinary[r],ordinary[r-3]+13);
        if (r>=24) ordinary[r]=std::max(ordinary[r],ordinary[r-12]+77);
    }
    for (int r=0; r<=N; ++r) std::cout << ordinary[r] << '\n';
}
