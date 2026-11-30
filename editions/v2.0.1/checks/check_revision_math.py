from collections import Counter
from decimal import Decimal as D, getcontext
from itertools import permutations, product

A = ((0, 1, 1, 1), (1, 0, 1j, -1j), (1, -1j, 0, 1j), (1, 1j, -1j, 0))
four = range(4)
A_plus_I = tuple(tuple(A[i][j] + (i == j) for j in four) for i in four)
seed = tuple(tuple(row[j] for j in (0, 1, 3, 2)) for row in A_plus_I)
orbit = []
for permutation in permutations(four):
    B = tuple(tuple(A[permutation[i]][permutation[j]] for j in four) for i in four)
    diagonal = (1,) + B[0][1:]
    if all(diagonal[i] * B[i][j] * diagonal[j].conjugate() == A[i][j]
           for i, j in product(four, repeat=2)):
        orbit.append(tuple(diagonal[i] * seed[permutation[i]][j]
                           for i, j in product(four, repeat=2)))
assert len(orbit) == len(set(orbit)) == 12
assert all(abs(value) == 1 for vector in orbit for value in vector)
for i, j, k, l in product(four, repeat=4):
    target = (12 * (i == k) * (j == l)
              + 6 * (A[i][k] * (j == l) + (i == k) * A[j][l])
              + 4 * A[i][k] * A[j][l])
    assert sum(vector[4*i+j] * vector[4*k+l].conjugate()
               for vector in orbit) == target
print('Bell orbit: 12 distinct flat phases and 256 exact outer-sum entries')

rays = tuple(tuple((1, 1j, -1, -1j).index(A_plus_I[i][j]) for i in four)
             for j in four)
lines = {tuple((entry + shift) % 4 for entry in ray)
         for ray in rays for shift in four}
slices = []
for r, *columns in product(rays, repeat=5):
    slice_rows = tuple(tuple((r[j] + columns[j][i]) % 4 for j in four) for i in four)
    if all(row in lines for row in slice_rows):
        slices.append(tuple(value for row in slice_rows for value in row))
assert len(slices) == len(set(slices)) == 28
fourth = {line[:3]: line[3] for line in lines}
assert len(fourth) == len(lines) == 16

cubes = set()
for ray in rays:
    for f0, f1, f2 in product(slices, repeat=3):
        s1 = tuple((value + ray[1]) % 4 for value in f1)
        s2 = tuple((value + ray[2]) % 4 for value in f2)
        prefixes = tuple(zip(f0, s1, s2))
        if any(prefix not in fourth for prefix in prefixes):
            continue
        f3 = tuple(fourth[prefix] for prefix in prefixes)
        if tuple((value - ray[3]) % 4 for value in f3) in slices:
            cubes.add(f0 + s1 + s2 + f3)
assert len(cubes) == 400

points = tuple(product(four, repeat=3))
def moment_terms(axes):
    terms = []
    for x, y in product(points, repeat=2):
        changed = tuple(axis for axis in range(3) if x[axis] != y[axis])
        if changed == axes:
            coefficient = 1
            for axis in axes:
                coefficient *= A[x[axis]][y[axis]]
            terms.append((16*x[0] + 4*x[1] + x[2],
                          16*y[0] + 4*y[1] + y[2], coefficient))
    return terms

axes = ((0, 1), (0, 2), (1, 2), (0, 1, 2))
operators = tuple(moment_terms(active) for active in axes)
classes = Counter()
for cube in cubes:
    z = tuple(1j**value for value in cube)
    moments = tuple(sum(z[i].conjugate() * coefficient * z[j]
                        for i, j, coefficient in terms) for terms in operators)
    assert all(value.imag == 0 for value in moments)
    pair1, pair2, pair3, triple = tuple(int(value.real) for value in moments)
    classes[pair1, pair2, pair3, triple] += 1
assert classes == {
    (144,144,144,216): 64, (192,144,144,288): 48, (144,192,144,288): 48,
    (144,144,192,288): 48, (180,180,180,288): 192,
}
slacks = Counter()
for (h12,h13,h23,tt), count in classes.items():
    slacks[3*tt - 2*(h12+h13+h23) + 216] += count
assert slacks == {0: 256, 120: 144}
print('Appendix reconstruction: 28 normalized slices, 400 cubes, all five moment classes')
print('Integer separator:', sorted(slacks.items()))

getcontext().prec = 90
sqrt3 = D(3).sqrt()
q = (2 + sqrt3) / 4
threshold = 1 - sqrt3 / 2
eps = D('1e-86')
for lam in (D(0), threshold / 2, threshold - D('2e-30'), threshold):
    a = 1 - lam / 2
    b = 1 - a
    delta = a - q
    w = a*b/(q*(1-q))
    expected = (a*a, a*b, a*b, b*b)
    pp, pq, qp, qq = (w*q*q+(1-w)*q, w*q*(1-q), w*(1-q)*q,
                      w*(1-q)**2+(1-w)*(1-q))
    for observed, target in zip((pp, pq, qp, qq), (a*a-delta, a*b, a*b, b*b+delta)):
        assert abs(observed - target) < eps
    assert abs(sum(abs(x-y) for x, y in zip(expected, (pp, pq, qp, qq)))
               - (threshold-lam)) < eps
    lhs = (a**3-delta) - 3*q*(a*a-delta) + 2*q**3 + 5*sqrt3/12*(a*a-delta-q*q)
    rhs = delta*(delta**2+5*sqrt3/12*delta-D(3)/16)
    assert abs(lhs-rhs) < eps
    if lam < threshold:
        assert lhs < 0

h = (1 + (D(5)/3).sqrt()) / 16
ell = (1-h)/15
m = (h.sqrt() + 15*ell.sqrt())/4
assert abs((h-D(1)/16)**2 + 15*(ell-D(1)/16)**2 - D(1)/144) < eps
lower = 2*(1-q*m*m)
upper = (22326979-10694120*sqrt3) / 21307456
assert D('0.1679700724516') < lower < upper < D('0.1785393722161')

rational_seed = [577 if 0 in x else (577, -48 - 575j, -48 + 575j)[sum(x)%3]
                 for x in points]
assert all(value * value.conjugate() == 577**2 for value in rational_seed)
moments = []
for mask in range(8):
    active = tuple(axis for axis in range(3) if (mask >> axis) & 1)
    terms = moment_terms(active)
    moment = sum(rational_seed[i].conjugate()*value*rational_seed[j]
                 for i,j,value in terms)
    assert moment.imag == 0
    moments.append((len(active), int(moment.real)))
weight = sum(D(moment) / sqrt3**count for count, moment in moments)/(577**2*512)
assert abs(2*(1-weight)-upper) < eps
print('Two-use weight and strict separator sign checked at zero, interior and near-threshold noise')
print('Zero-noise lower and upper bounds:', f'{lower:.22f}', f'{upper:.22f}')
