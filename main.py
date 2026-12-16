import math
import os


def small_primes(limit=1000):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(limit ** 0.5) + 1):
        if sieve[i]:
            start = i * i
            sieve[start:limit + 1:i] = b"\x00" * ((limit - start) // i + 1)
    return [i for i in range(limit + 1) if sieve[i]]


PRIMES = small_primes()

CHUNKS = []
_chunk = []
_product = 1
for _p in PRIMES:
    if _product * _p >= (1 << 62):
        CHUNKS.append((_product, _chunk))
        _chunk = []
        _product = 1
    _chunk.append(_p)
    _product *= _p
CHUNKS.append((_product, _chunk))

PM1_EXPONENT = 1
for _p in PRIMES:
    if _p > 200:
        break
    _power = _p
    while _power * _p <= 200:
        _power *= _p
    PM1_EXPONENT *= _power
PM1_EXPONENT *= (1 << 24) * 14348907


def is_prime(n):
    if n < 4294967296:
        bases = (2, 7, 61)
    elif n < 2152302898747:
        bases = (2, 3, 5, 7, 11)
    elif n < 3474749660383:
        bases = (2, 3, 5, 7, 11, 13)
    elif n < 341550071728321:
        bases = (2, 3, 5, 7, 11, 13, 17)
    else:
        bases = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    n_minus_one = n - 1
    for a in bases:
        if a >= n:
            a %= n
            if a == 0:
                continue
        x = pow(a, d, n)
        if x == 1 or x == n_minus_one:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n_minus_one:
                break
        else:
            return False
    return True


def strip_small(n, fac):
    gcd = math.gcd
    for product, primes in CHUNKS:
        if n == 1:
            break
        first = primes[0]
        if first * first > n:
            fac[n] = fac.get(n, 0) + 1
            return 1
        if gcd(n, product) > 1:
            for p in primes:
                if n % p == 0:
                    exponent = 1
                    n //= p
                    while n % p == 0:
                        n //= p
                        exponent += 1
                    fac[p] = exponent
                    if n == 1:
                        break
    return n


def brent_one(n, c):
    while True:
        y = 2
        r = 1
        q = 1
        g = 1
        x = 2
        ys = 2
        while g == 1:
            x = y
            for _ in range(r // 2):
                y = (y * y + c) % n
                y = (y * y + c) % n
            if r & 1:
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                lim = 128 if r - k > 128 else r - k
                for _ in range(lim // 2):
                    y = (y * y + c) % n
                    q *= x - y
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                if lim & 1:
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                g = math.gcd(q, n)
                k += 128
            r <<= 1
        if g < n:
            return g
        while True:
            ys = (ys * ys + c) % n
            g = math.gcd(x - ys, n)
            if g > 1:
                break
        if g < n:
            return g
        c += 2


def split_group(group, out):
    rest = []
    packed = 1
    for n in group:
        packed *= n
    g = math.gcd(pow(2, PM1_EXPONENT, packed) - 1, packed)
    if g > 1:
        for n in group:
            gn = math.gcd(g, n)
            if 1 < gn < n:
                out[n] = gn
            else:
                rest.append(n)
    else:
        rest = list(group)
    if not rest:
        return
    if len(rest) == 1:
        out[rest[0]] = brent_one(rest[0], 1)
        return
    remaining = rest
    modulus = 1
    for n in remaining:
        modulus *= n
    y = 2
    r = 1
    q = 1
    while remaining:
        x = y
        for _ in range(r // 2):
            y = (y * y + 1) % modulus
            y = (y * y + 1) % modulus
        if r & 1:
            y = (y * y + 1) % modulus
        k = 0
        while k < r and remaining:
            ys = y
            lim = 128 if r - k > 128 else r - k
            for _ in range(lim // 2):
                y = (y * y + 1) % modulus
                q *= x - y
                y = (y * y + 1) % modulus
                q = q * (x - y) % modulus
            if lim & 1:
                y = (y * y + 1) % modulus
                q = q * (x - y) % modulus
            g = math.gcd(q, modulus)
            k += 128
            if g > 1:
                solved = []
                for n in remaining:
                    gn = math.gcd(g, n)
                    if gn > 1:
                        if gn < n:
                            solved.append((n, gn))
                        else:
                            yy = ys % n
                            xx = x % n
                            found = None
                            for _ in range(lim):
                                yy = (yy * yy + 1) % n
                                gg = math.gcd(xx - yy, n)
                                if gg > 1:
                                    found = gg
                                    break
                            if found is not None and found < n:
                                solved.append((n, found))
                            else:
                                solved.append((n, brent_one(n, 3)))
                if solved:
                    for n, factor in solved:
                        out[n] = factor
                        remaining.remove(n)
                    if not remaining:
                        break
                    modulus = 1
                    for n in remaining:
                        modulus *= n
                    y %= modulus
                    x %= modulus
                    q %= modulus
        r <<= 1


def sigma_all(xs):
    facs = {}
    pending = []
    for x in dict.fromkeys(xs):
        fac = {}
        facs[x] = fac
        rest = strip_small(x, fac)
        if rest > 1:
            pending.append((rest, 1, x))
    while pending:
        next_pending = []
        composite_jobs = {}
        for value, mult, owner in pending:
            root = math.isqrt(value)
            if root * root == value:
                next_pending.append((root, mult * 2, owner))
                continue
            if value >= (1 << 40):
                cube_root = round(value ** (1.0 / 3.0))
                cubed = None
                for candidate in (cube_root - 1, cube_root, cube_root + 1):
                    if candidate > 1 and candidate ** 3 == value:
                        cubed = candidate
                        break
                if cubed is not None:
                    next_pending.append((cubed, mult * 3, owner))
                    continue
            if is_prime(value):
                fac = facs[owner]
                fac[value] = fac.get(value, 0) + mult
            else:
                composite_jobs.setdefault(value, []).append((mult, owner))
        if composite_jobs:
            values = sorted(
                composite_jobs,
                key=lambda v: (v.bit_length(), v),
                reverse=True,
            )
            splits = {}
            for i in range(0, len(values), 6):
                split_group(values[i:i + 6], splits)
            for value, jobs in composite_jobs.items():
                factor = splits[value]
                other = value // factor
                for mult, owner in jobs:
                    next_pending.append((factor, mult, owner))
                    next_pending.append((other, mult, owner))
        pending = next_pending
    answers = {}
    for x, fac in facs.items():
        total = 1
        for p, exponent in fac.items():
            total *= (pow(p, exponent + 1) - 1) // (p - 1)
        answers[x] = total
    return answers


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    name = os.listdir(in_dir)[0]
    with open(os.path.join(in_dir, name), "rb") as handle:
        data = handle.read()
    nums = list(map(int, data.split()))
    xs = nums[1:1 + nums[0]] if nums else []
    answers = sigma_all(xs)
    out_name = name[:-3] + ".out" if name.endswith(".in") else name + ".out"
    text = "\n".join(str(answers[x]) for x in xs)
    if text:
        text += "\n"
    with open(os.path.join(out_dir, out_name), "w") as handle:
        handle.write(text)


if __name__ == "__main__":
    main()
