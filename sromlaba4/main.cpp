using namespace std;

bool isPrime(uint64_t n) {
    if (n < 2) return false;
    if (n % 2 == 0) return n == 2;
    for (uint64_t d = 3; d * d <= n; d += 2) {
        if (n % d == 0) return false;
    }
    return true;
}


uint64_t modPow(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1;
    base %= mod;
    while (exp > 0) {
        if (exp & 1ULL) {
            res = (res * base) % mod;
        }
        base = (base * base) % mod;
        exp >>= 1;
    }
    return res;
}

bool checkONBType2(uint64_t m) {
    uint64_t p = 2 * m + 1;
    cout << "Checking ONB Type 2 for m = " << m << ":\n";
    cout << "1) p = 2m + 1 = " << p << " -> ";

    if (!isPrime(p)) {
        cout << "NOT prime. ONB Type 2 does not exist.\n";
        return false;
    }
    cout << "PRIME.\n";

    uint64_t k = 1;
    while (modPow(2, k, p) != 1) {
        ++k;
    }

    bool condA = (k == 2 * m);
    bool condB = ((p % 4 == 3) && (k == m));

    cout << "   Condition a) k == 2m (" << 2 * m << "): " << (condA ? "Yes" : "No") << "\n";
    cout << "   Condition b) p == 3 (mod 4) AND k == m (" << m << "): " << (condB ? "Yes" : "No") << "\n";

    return condA || condB;
}

class GF2mONB {
public:
    static constexpr size_t M = 293;
    static constexpr size_t WORDS = (M + 63) / 64;
    static constexpr uint64_t TOP_MASK = (1ULL << (M % 64)) - 1ULL;

    GF2mONB() {
        blocks.fill(0);
    }

    static GF2mONB zero() {
        return GF2mONB();
    }

    static GF2mONB one() {
        GF2mONB res;
        res.blocks.fill(~0ULL);
        res.blocks[WORDS - 1] &= TOP_MASK;
        return res;
    }

    bool operator==(const GF2mONB& other) const {
        return blocks == other.blocks;
    }

    string toString() const {
        string res;

        for (size_t i = 0; i < M; ++i) {
            uint64_t bit = (blocks[i / 64] >> (i % 64)) & 1ULL;
            res.push_back(bit ? '1' : '0');
        }
        return res;
    }

    static GF2mONB fromString(const string& binStr) {
        if (binStr.size() > M) {
            throw invalid_argument("string more than 293!");
        }

        GF2mONB res;
        for (size_t i = 0; i < binStr.size(); ++i) {
            char c = binStr[i];
            if (c == '1') {
                res.blocks[i / 64] |= (1ULL << (i % 64));
            }
            else if (c != '0') {
                throw invalid_argument("Only '0' and '1'!");
            }
        }
        return res;
    }

private:
    array<uint64_t, WORDS> blocks;
};
