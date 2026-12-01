#include <iostream>
#include <array>
#include <cstdint>
#include <string>
#include <stdexcept>
#include <vector>
#include <cassert>
#include <chrono>
#include <iomanip>
#include <random>
#include <x86intrin.h>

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

    static string hexToBin(const string& hexStr) {
        string bin;
        bin.reserve(hexStr.size() * 4);
        for (char c : hexStr) {
            int val = 0;
            if (c >= '0' && c <= '9') val = c - '0';
            else if (c >= 'A' && c <= 'F') val = c - 'A' + 10;
            else if (c >= 'a' && c <= 'f') val = c - 'a' + 10;
            else throw invalid_argument("Invalid hex character!");

            for (int b = 3; b >= 0; --b) {
                bin.push_back(((val >> b) & 1) ? '1' : '0');
            }
        }
        return bin;
    }

    static GF2mONB fromHex(const string& hexStr) {
        string bin = hexToBin(hexStr);

        if (bin.size() > M) {
            size_t extra = bin.size() - M;
            for (size_t i = 0; i < extra; ++i) {
                if (bin[i] != '0') {
                    throw invalid_argument("Hex value exceeds 293 bits!");
                }
            }
            bin = bin.substr(extra);
        } else if (bin.size() < M) {
            bin = string(M - bin.size(), '0') + bin;
        }

        return fromString(bin);
    }

    string toHex() const {
        static const char* HEX_DIGITS = "0123456789ABCDEF";
        string bin = toString();

        size_t pad = (4 - (M % 4)) % 4;
        bin = string(pad, '0') + bin;

        string hex;
        hex.reserve(bin.size() / 4);
        for (size_t i = 0; i < bin.size(); i += 4) {
            int val = ((bin[i] - '0') << 3) |
                      ((bin[i + 1] - '0') << 2) |
                      ((bin[i + 2] - '0') << 1) |
                      (bin[i + 3] - '0');
            hex.push_back(HEX_DIGITS[val]);
        }
        return hex;
    }

private:
    array<uint64_t, WORDS> blocks;
};

void check(const string& name, bool condition) {
    cout << name << "? " << (condition ? "Yes" : "No") << "\n";
}

void testAddition() {
    cout << "=== 1. Addition ===\n";
    GF2mONB a = GF2mONB::fromString("1101");
    GF2mONB b = GF2mONB::fromString("1011");
    GF2mONB c = a + b;

    cout << "toString() size: " << c.toString().size() << " bit\n";
    cout << "a     = " << a.toString().substr(0, 8) << "...\n";
    cout << "b     = " << b.toString().substr(0, 8) << "...\n";
    cout << "a + b = " << c.toString().substr(0, 8) << "...\n";

    check("a + 0 == a", (a + GF2mONB::zero()) == a);
    check("a + a == 0", (a + a) == GF2mONB::zero());
    check("a + b == b + a", (a + b) == (b + a));
    cout << "\n";
}

void testMultiplication() {
    cout << "=== 2. Multiplication ===\n";
    GF2mONB a = GF2mONB::fromString("101");
    GF2mONB b = GF2mONB::fromString("11");
    GF2mONB c = GF2mONB::fromString("1101" + string(100, '0') + "101");
    GF2mONB prod1 = a * b;

    cout << "a     = " << a.toString().substr(0, 18) << "...\n";
    cout << "b     = " << b.toString().substr(0, 18) << "...\n";
    cout << "a * b = " << prod1.toString().substr(0, 18) << "...\n";

    check("a * b == b * a", (a * b) == (b * a));
    check("a * 1 == a", (a * GF2mONB::one()) == a);
    check("a * 0 == 0", (a * GF2mONB::zero()) == GF2mONB::zero());
    check("(a + b) * c == b * c + c * a", ((a + b) * c) == ((b * c) + (c * a)));
    cout << "\n";
}

void testSquaring() {
    cout << "=== 3. Square ===\n";
    GF2mONB s1 = GF2mONB::fromString("1" + string(200, '0') + "101101");
    GF2mONB s2 = GF2mONB::fromString("11001" + string(150, '0') + "11");

    check("s1.square() == s1 * s1", s1.square() == (s1 * s1));
    check("(s1 + s2)^2 == s1^2 + s2^2", (s1 + s2).square() == (s1.square() + s2.square()));
    cout << "\n";
}

void testTrace() {
    cout << "=== 4. Trace ===\n";
    GF2mONB s1 = GF2mONB::fromString("1" + string(200, '0') + "101101");
    GF2mONB s2 = GF2mONB::fromString("11001" + string(150, '0') + "11");

    check("Tr(0) == 0", GF2mONB::zero().trace() == 0);
    check("Tr(1) == 1", GF2mONB::one().trace() == 1);
    check("Tr(s1 + s2) == Tr(s1) ^ Tr(s2)", (s1 + s2).trace() == (s1.trace() ^ s2.trace()));
    check("Tr(s1^2) == Tr(s1)", s1.square().trace() == s1.trace());
    cout << "Tr(s1) = " << s1.trace() << "\n";
    cout << "\n";
}

void testPow() {
    cout << "=== 5. Pow ===\n";
    GF2mONB d = GF2mONB::fromString("1" + string(200, '0') + "101101");
    GF2mONB maxExp = GF2mONB::one();

    check("d^0 == 1", d.pow(GF2mONB::zero()) == GF2mONB::one());
    check("d^1 == d", d.pow(GF2mONB::fromHex("1")) == d);
    check("d^2 == d.square()", d.pow(GF2mONB::fromHex("2")) == d.square());
    check("d^3 == d * d * d", d.pow(GF2mONB::fromHex("3")) == (d * d * d));
    check("d^(2^293 - 1) == 1", d.pow(maxExp) == GF2mONB::one());
    cout << "\n";
}

void testInverse() {
    cout << "=== 6. Inverse ===\n";
    GF2mONB d = GF2mONB::fromString("1" + string(200, '0') + "101101");
    GF2mONB d_inv = d.inverse();

    check("d * d^(-1) == 1", (d * d_inv) == GF2mONB::one());
    check("(d^(-1))^(-1) == d", d_inv.inverse() == d);
    check("1^(-1) == 1", GF2mONB::one().inverse() == GF2mONB::one());
    cout << "\n";
}

void test2() {
    string hexA   = "1AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA";
    string hexB   = "05555555555555555555555555555555555555555555555555555555555555555555555555";
    string expHex = "0";

    GF2mONB a = GF2mONB::fromHex(hexA);
    GF2mONB b = GF2mONB::fromHex(hexB);
    GF2mONB expElem = GF2mONB::fromHex(expHex);

    cout << "\n--- test2 (HEX) ---\n";
    cout << "a         = " << a.toHex() << "\n";
    cout << "b         = " << b.toHex() << "\n";
    cout << "exp       = " << expElem.toHex() << "\n";
    cout << "a + b     = " << (a + b).toHex() << "\n";
    cout << "a * b     = " << (a * b).toHex() << "\n";
    cout << "a^2       = " << a.square().toHex() << "\n";
    cout << "trace(a)  = " << a.trace() << "\n";
    cout << "a^exp     = " << a.pow(expElem).toHex() << "\n";
    cout << "a^(-1)    = " << a.inverse().toHex() << "\n";
}

GF2mONB randomGF2mONB(mt19937_64& rng) {
    string s;
    s.reserve(GF2mONB::M);
    for (size_t i = 0; i < GF2mONB::M; ++i) {
        s.push_back((rng() & 1ULL) ? '1' : '0');
    }
    GF2mONB res = GF2mONB::fromString(s);
    return (res == GF2mONB::zero()) ? GF2mONB::one() : res;
}

template <typename Func>
void benchmarkOp(const string& name, size_t iterations, Func func) {
    auto tStart = chrono::high_resolution_clock::now();
    uint64_t cStart = __rdtsc();

    for (size_t i = 0; i < iterations; ++i) {
        func(i);
    }

    uint64_t cEnd = __rdtsc();
    auto tEnd = chrono::high_resolution_clock::now();

    double avgNs = chrono::duration<double, nano>(tEnd - tStart).count() / iterations;
    double avgCycles = static_cast<double>(cEnd - cStart) / iterations;

    cout << left << setw(22) << name
         << right << setw(12) << iterations
         << setw(16) << fixed << setprecision(1) << avgNs
         << setw(16) << fixed << setprecision(1) << avgCycles << "\n";
}

void runBenchmarks() {
    cout << "\n=== Benchmarks ===\n";

    mt19937_64 rng(42);
    constexpr size_t POOL = 256;
    vector<GF2mONB> A(POOL), B(POOL), E(POOL);
    for (size_t i = 0; i < POOL; ++i) {
        A[i] = randomGF2mONB(rng);
        B[i] = randomGF2mONB(rng);
        E[i] = randomGF2mONB(rng);
    }

    GF2mONB sink = A[0] * B[0];
    int traceSink = 0;

    cout << left << setw(22) << "Operation"
         << right << setw(12) << "Iterations"
         << setw(16) << "Avg Time (ns)"
         << setw(16) << "Avg Cycles" << "\n";
    cout << string(66, '-') << "\n";

    benchmarkOp("Addition (a + b)", 1000000, [&](size_t i) {
        sink = sink + (A[i & 255] + B[i & 255]);
    });

    benchmarkOp("Squaring (a^2)", 1000000, [&](size_t i) {
        sink = sink + A[i & 255].square();
    });

    benchmarkOp("Trace Tr(a)", 1000000, [&](size_t i) {
        traceSink ^= A[i & 255].trace();
    });

    benchmarkOp("Multiplication (a*b)", 1000, [&](size_t i) {
        sink = sink + (A[i & 255] * B[i & 255]);
    });

    benchmarkOp("Pow (a^e)", 10, [&](size_t i) {
        sink = sink + A[i & 255].pow(E[i & 255]);
    });

    benchmarkOp("Inverse (a^-1)", 10, [&](size_t i) {
        sink = sink + A[i & 255].inverse();
    });

    volatile int keepTrace = traceSink;
    volatile bool keepSink = (sink == GF2mONB::zero());
}

int main() {
    checkONBType2(293);
    cout << "\n";

    testAddition();
    testMultiplication();
    testSquaring();
    testTrace();
    testPow();
    testInverse();

    runBenchmarks();

    test2();

    return 0;
}
