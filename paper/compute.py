"""Exact zero-float verifier for online strategy-proof facility reallocation."""
# Standard Library
from fractions import Fraction
from itertools import combinations_with_replacement, product

# First Party
from ouropen_emit import Emitter


# --- Core test/reset branch verifier (verbatim in Box 1) ---
def paired_medians(rows, k):
    out = []
    for t, row in enumerate(rows):
        anchor = out[-1] if t % 2 else 0
        out.append(sorted((*row, anchor))[k])
    return out


def check_branch(k, tests):
    L = len(tests)
    ref = (0,) * k + (1,) * k
    rows = [ref] * L
    assert paired_medians(rows, k) == [0] * L
    dists = []
    for t, test in enumerate(tests):
        old = paired_medians(rows, k)
        z = old[t]
        dists.append(abs(z - 1))
        for i in range(k):
            pre = paired_medians(rows, k)
            b = z if test else 1
            row = list(rows[t])
            row[i] = b
            rows[t] = tuple(row)
            post = paired_medians(rows, k)
            if test:
                assert post[t] == z
            else:
                assert post[t] >= pre[t]
            lhs = abs(b - post[t]) + sum(
                map(abs, post[t + 1:])
            )
            rhs = abs(b - pre[t]) + sum(
                map(abs, pre[t + 1:])
            )
            assert lhs <= rhs
        y = paired_medians(rows, k)
        chg = 0 if test else abs(y[t] - z)
        assert (
            sum(map(abs, y[t + 1:]))
            <= sum(map(abs, old[t:])) - abs(z) + chg
        )
    rows.append((1,) * (2 * k))
    y = paired_medians(rows, k)
    a = sum(d for d, t in zip(dists, tests) if t)
    b = sum(
        abs(v - 1)
        for v, t in zip(y, tests + (0,)) if not t
    )
    j = sum(
        dists[t] for t in range(L - 1)
        if tests[t] and tests[t + 1]
    )
    assert L <= 2 * sum(dists) - a + b
    return sum(dists), a, j, a - tests[-1] * dists[-1]


def check_local_steps():
    for a, b, u, v in product((0, 1), repeat=4):
        assert abs(b - u) - abs(b - v) <= abs(u - v)
        assert abs(u - v) <= abs(u - b) + abs(v - b)
        assert abs(u - b) + abs(u - a) >= abs(a - b)
        assert abs(u - v) <= abs(u - a) + abs(a - b) + abs(b - v)
        assert abs(a - u) + abs(u - v) + abs(a - b) + abs(v - b) >= 2 * abs(u - b)

    grid = range(-3, 4)
    grid_quads = 0
    for a, b, u, v in product(grid, repeat=4):
        grid_quads += 1
        if abs(a - u) <= abs(a - v) and abs(b - v) <= abs(b - u):
            assert a >= b or u <= v
            assert b != u or v == u

    for n in range(1, 15):
        h = (n + 1) // 2
        ratio = Fraction(n - h + 2, h)
        if n % 2:
            assert ratio == Fraction(n + 3, n + 1)
            assert h + 1 == ratio * (n - h + 1)
        else:
            assert ratio == Fraction(n + 4, n)
        for zeros in range(n + 1):
            reports = [0] * zeros + [1] * (n - zeros)
            m = reports[h - 1]
            for v in (0, 1):
                cost = sum(abs(v - x) for x in reports)
                median_cost = sum(abs(m - x) for x in reports)
                assert median_cost + 2 * abs(m - v) <= ratio * cost
        for others in combinations_with_replacement((-1, 0, 2), n - 1):
            ys = [sorted((*others, x))[h - 1] for x in grid]
            for x, y in zip(grid, ys):
                assert abs(x - y) == min(abs(x - v) for v in ys)
    return grid_quads


def check_disjoint_runs(length=7):
    pairs = 0
    for tests in product((0, 1), repeat=length):
        flags = (0,) + tests + (0,)
        for path in product((0, 1), repeat=length + 2):
            pairs += 1
            move = sum(abs(u - v) for u, v in zip(path, path[1:]))
            ends = sum(path[t] for t in range(1, length + 1)
                       if flags[t] and not flags[t + 1])
            resets = sum(path[t] for t in range(1, length + 2)
                         if not flags[t])
            assert move + 2 * resets + path[0] >= 2 * ends
    return pairs


def check_averaging(depth=8):
    total_branches = 0
    for k in (1, 2, 4):
        branches = [(bits, check_branch(k, bits))
                    for bits in product((0, 1), repeat=depth)]
        total_branches += len(branches)
        for p in (Fraction(1, 13), Fraction(1, 4), Fraction(1, 2)):
            totals = [Fraction(0)] * 4
            mass = Fraction(0)
            for bits, values in branches:
                weight = p**sum(bits) * (1 - p)**bits.count(0)
                mass += weight
                for i, value in enumerate(values):
                    totals[i] += weight * value
            all_d, a, j, early = totals
            assert mass == 1 and a == p * all_d and j == p * early
    return total_branches


def check_algebra():
    pts = 0
    for k, i in product(range(1, 8), repeat=2):
        pts += 1
        delta = Fraction(2 * i, 7)
        r = 1 + (2 - delta) / k
        p = delta / 4
        weight = (2 / p - 1 + r / 2) / (delta - 2 * p)
        gap = (16 * (2 - delta) * (k - 1) / k + 9 * delta
               + delta * ((3 - r) * (r + 2) + (3 - r)
                          + r * (2 * k - delta) / (2 * k)))
        assert weight > 0 and gap >= 0
        for index in range(5):
            length, a, b, j = (int(index == t) for t in range(4))
            prefix = (2 / p - 1) * a + b - length
            service = r * (1 + k * a) / (2 * k) - b
            movement = r + 1 + 2 * j - delta * a
            adjacent = 2 * (p * a - j)
            total = prefix + service + weight * (movement + adjacent)
            assert 64 - delta**2 * length == gap + delta**2 * total
    return pts


def check_phantom_zero_witness():
    # n=2, T=2, s=0: phantomZeroMech outputs median(x_1^t, x_2^t, 0) at each stage.
    # On binary/small rational grids, verify worst ratio <= 5/2 < 3 = R_2.
    grid = (Fraction(-2), Fraction(-1), Fraction(0), Fraction(1), Fraction(2))
    worst = Fraction(0)
    tested = 0
    for x00, x10, x01, x11 in product(grid, repeat=4):
        y0 = sorted((x00, x10, Fraction(0)))[1]
        y1 = sorted((x01, x11, Fraction(0)))[1]
        alg = (abs(y0) + abs(y0 - x00) + abs(y0 - x10)
               + abs(y1 - y0) + abs(y1 - x01) + abs(y1 - x11))
        # Offline optimum is attained at candidates in {0, x00, x10, x01, x11}
        cands = {Fraction(0), x00, x10, x01, x11}
        opt = min(
            abs(v0) + abs(v0 - x00) + abs(v0 - x10)
            + abs(v1 - v0) + abs(v1 - x01) + abs(v1 - x11)
            for v0 in cands for v1 in cands
        )
        tested += 1
        if opt > 0:
            ratio = Fraction(alg, opt)
            assert ratio <= Fraction(5, 2)
            if ratio > worst:
                worst = ratio
    assert worst <= Fraction(5, 2)
    return tested, worst


def main():
    e = Emitter()
    run_len = 7
    tree_depth = 8
    e.emit('run_cut_length', run_len, note='input_param: horizon length in exhaustive disjoint-run check')
    e.emit('tree_depth', tree_depth, note='input_param: branch depth in finite Bernoulli averaging check')

    grid_quads = check_local_steps()
    e.check('local_steps', True, f'verified {grid_quads} grid quadruples and n=1..14 median bounds')
    e.emit('grid_quads', grid_quads)

    run_pairs = check_disjoint_runs(run_len)
    e.check('disjoint_runs', True, f'verified {run_pairs} binary-cut test/path pairs at L={run_len}')
    e.emit('run_pairs', run_pairs)

    tree_branches = check_averaging(tree_depth)
    e.check('prefix_and_averaging', True, f'verified {tree_branches} adaptive branches across k in (1,2,4)')
    e.emit('tree_branches', tree_branches)

    alg_pts = check_algebra()
    e.check('finite_horizon_algebra', True, f'verified degree<=6 polynomial identity on {alg_pts} grid points')
    e.emit('alg_pts', alg_pts)

    pz_tested, pz_worst = check_phantom_zero_witness()
    e.check('phantom_zero_witness', True, f'n=2, T=2, s=0 phantomZeroMech worst ratio = {pz_worst} across {pz_tested} inputs')
    e.emit('pz_tested', pz_tested)

    # Representative table of exact optimal ratios R_n and finite-horizon lower bounds
    rows = []
    for n in (1, 2, 3, 4, 5, 6, 10):
        h = (n + 1) // 2
        if n % 2 == 1:
            r = Fraction(n + 3, n + 1)
            par = 'Odd'
            lb101 = f'${r.numerator}/{r.denominator}$ (exact)'
            lb10001 = f'${r.numerator}/{r.denominator}$ (exact)'
        else:
            k = n // 2
            r = Fraction(n + 4, n)
            par = 'Even'
            # T=101 -> sqrt(T-1)=10; T=10001 -> sqrt(T-1)=100
            g101 = r - Fraction(8, k * 10)
            g10001 = r - Fraction(8, k * 100)
            def fmt3(frac):
                m = int(frac * 1000)
                return f'{m // 1000}.{m % 1000:03d}'
            lb101 = f'${g101.numerator}/{g101.denominator}$ (${fmt3(g101)}$)'
            lb10001 = f'${g10001.numerator}/{g10001.denominator}$ (${fmt3(g10001)}$)'
        r_str = f'${r.numerator}$' if r.denominator == 1 else f'${r.numerator}/{r.denominator}$'
        rows.append(f'${n}$ & {par} & ${h}$ & {r_str} & {lb101} & {lb10001} \\\\')
    e.emit_table('ratio_table', '\n'.join(rows))

    e.save()


if __name__ == '__main__':
    main()
