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
    cout << "Checking for m = " << m << ":\n";
    cout << "1) p = 2m + 1 = " << p << " -> ";

    if (!isPrime(p)) {
        cout << "NOT prime.\n";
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
            throw invalid_argument("string more than 293");
        }

        GF2mONB res;
        for (size_t i = 0; i < binStr.size(); ++i) {
            char c = binStr[i];
            if (c == '1') {
                res.blocks[i / 64] |= (1ULL << (i % 64));
            }
            else if (c != '0') {
                throw invalid_argument("Only '0' and '1'");
            }
        }
        return res;
    }

    GF2mONB operator+(const GF2mONB& other) const {
        GF2mONB res;
        for (size_t i = 0; i < WORDS; ++i) {
            res.blocks[i] = blocks[i] ^ other.blocks[i];
        }
        return res;
    }

    uint64_t getBit(size_t i) const {
        return (blocks[i / 64] >> (i % 64)) & 1ULL;
    }

    GF2mONB cyclicShiftLeft1() const {
        GF2mONB res;
        uint64_t u0 = blocks[0] & 1ULL;

        for (size_t w = 0; w < WORDS - 1; ++w) {
            res.blocks[w] = (blocks[w] >> 1) | ((blocks[w + 1] & 1ULL) << 63);
        }
        res.blocks[WORDS - 1] = (blocks[WORDS - 1] >> 1) | (u0 << ((M - 1) % 64));
        return res;
    }

    static const array<vector<size_t>, M>& getLambda() {
        static array<vector<size_t>, M> lambda;
        static bool initialized = false;

        if (!initialized) {
            constexpr uint64_t p = 2 * M + 1;
            array<uint64_t, M> pow2;
            pow2[0] = 1;
            for (size_t i = 1; i < M; ++i) {
                pow2[i] = (pow2[i - 1] * 2) % p;
            }

            for (size_t i = 0; i < M; ++i) {
                for (size_t j = 0; j < M; ++j) {
                    uint64_t a = pow2[i];
                    uint64_t b = pow2[j];

                    bool c1 = (a + b) % p == 1;
                    bool c2 = (a + p - b) % p == 1;
                    bool c3 = (b + p - a) % p == 1;
                    bool c4 = (2 * p - a - b) % p == 1;

                    if (c1 || c2 || c3 || c4) {
                        lambda[i].push_back(j);
                    }
                }
            }
            initialized = true;
        }
        return lambda;
    }

    GF2mONB operator*(const GF2mONB& other) const {
        const auto& lambda = getLambda();
        GF2mONB z;
        GF2mONB u = *this;
        GF2mONB v = other;

        for (size_t k = 0; k < M; ++k) {
            uint64_t zk = 0;
            for (size_t i = 0; i < M; ++i) {
                if (u.getBit(i)) {
                    for (size_t j : lambda[i]) {
                        zk ^= v.getBit(j);
                    }
                }
            }
            if (zk) {
                z.blocks[k / 64] |= (1ULL << (k % 64));
            }

            u = u.cyclicShiftLeft1();
            v = v.cyclicShiftLeft1();
        }
        return z;
    }

    int trace() const {
        uint64_t res = 0;
        for (size_t i = 0; i < M; ++i) {
            res ^= getBit(i);
        }
        return static_cast<int>(res);
    }

    GF2mONB square() const {
        GF2mONB res;
        uint64_t um1 = (blocks[WORDS - 1] >> ((M - 1) % 64)) & 1ULL;

        res.blocks[0] = (blocks[0] << 1) | um1;
        for (size_t w = 1; w < WORDS; ++w) {
            res.blocks[w] = (blocks[w] << 1) | (blocks[w - 1] >> 63);
        }
        res.blocks[WORDS - 1] &= TOP_MASK;
        return res;
    }

    GF2mONB pow(const GF2mONB& exp) const {
        GF2mONB res = GF2mONB::one();

        for (size_t i = 0; i < M; ++i) {
            res = res.square();
            if (exp.getBit(i)) {
                res = res * (*this);
            }
        }
        return res;
    }

    GF2mONB inverse() const {
        if (*this == GF2mONB::zero()) {
            throw invalid_argument("Zero element has no inverse");
        }

        GF2mONB exp = GF2mONB::one();
        exp.blocks[WORDS - 1] &= ~(1ULL << ((M - 1) % 64));
        return pow(exp);
    }

private:
    array<uint64_t, WORDS> blocks;
};
