#!/usr/bin/env python3
"""Exact checks for input-independent.md (Erdos 424). Stdlib only; run: python3 input-certificate.py"""
from fractions import Fraction as F
from itertools import product

D = 36
ALIVE = range(3, 36)
Z, LAM = F(51, 50), F(2499, 2500)
EXP = {2: (1, 0, 0, 0), 3: (0, 1, 0, 0), 5: (0, 0, 1, 0), 9: (0, 2, 0, 0), 14: (1, 0, 0, 1)}
V = [(2, -2, 2, -9), (1, -2, 1, 9), (1, 0, -2, 0)]
RHO = (24, 27, 12, 2)
# control states: CTL[k] = (state, letter when h_k > 0, letter when h_k <= 0)
CTL = [(13, 3, 5), (20, 3, 2), (23, 2, 3)]

def fixed(j):
    if j <= 4: return 14
    if j <= 7: return 9
    if j <= 12: return 5
    if 14 <= j <= 19 or j == 21: return 3
    if j == 22 or j >= 24: return 2

def letters(j, k=None, sg=None):
    """letters possible at state j, given the sign of h_k (None: any sign)"""
    for kk, (s, pos, neg) in enumerate(CTL):
        if j == s:
            if kk == k: return [pos if sg > 0 else neg]
            return [pos, neg]
    return [fixed(j)]

def dot(v, a): return sum(x * y for x, y in zip(v, EXP[a]))

# U[2k] for +h_k, U[2k+1] for -h_k
U = [
    [0, 0, 0, 3000, 3198, 3174, 3284, 3577, 3487, 3665, 3439, 3796, 3665, 3009, 3323, 3500, 3210, 3174, 3284, 3615, 3328, 3597, 3729, 3933, 3480, 3557, 3328, 3597, 3611, 3995, 3669, 3611, 3965, 3795, 4046, 4407],
    [0, 0, 0, 4267, 4075, 3942, 3969, 3692, 3744, 3333, 3726, 3502, 3468, 3262, 3966, 3673, 3720, 3942, 4028, 3691, 3864, 3720, 3411, 3483, 3244, 3681, 3692, 3720, 3655, 3322, 3337, 3572, 3362, 3330, 3225, 3000],
    [0, 0, 0, 3919, 4046, 3000, 3006, 3137, 3385, 3421, 3148, 3347, 3315, 3517, 3056, 3181, 3172, 3000, 3006, 3215, 3151, 3176, 3475, 3371, 3489, 3185, 3151, 3176, 3231, 3495, 3407, 3231, 3434, 3389, 3484, 3635],
    [0, 0, 0, 3129, 3000, 4104, 4029, 3878, 3664, 3579, 3869, 3585, 3656, 3551, 4015, 3828, 3894, 4104, 3876, 3810, 3485, 3770, 3553, 3656, 3535, 3847, 3923, 3770, 3558, 3536, 3621, 3774, 3480, 3627, 3486, 3356],
    [0, 0, 0, 3249, 3357, 3150, 3243, 3383, 3130, 3000, 3071, 3098, 3164, 3256, 3256, 3060, 3229, 3150, 3265, 3196, 3322, 3299, 3130, 3150, 3278, 3224, 3257, 3299, 3381, 3206, 3320, 3347, 3363, 3404, 3455, 3604],
    [0, 0, 0, 3334, 3205, 3450, 3310, 3187, 3458, 3611, 3534, 3417, 3431, 3348, 3321, 3523, 3369, 3450, 3310, 3268, 3345, 3227, 3468, 3104, 3325, 3357, 3345, 3227, 3224, 3224, 3278, 3224, 3163, 3189, 3116, 3000],
]

# 1. every T_a maps the cell onto alive cells
for j in ALIVE:
    for a in letters(j):
        assert 3 <= a * j - D and a * j - D + a <= D, (j, a)
# 2. functionals vanish on RHO and, with Omega, are independent
for v in V: assert sum(x * y for x, y in zip(v, RHO)) == 0
def det(m):
    if len(m) == 1: return m[0][0]
    return sum((-1) ** c * m[0][c] * det([r[:c] + r[c+1:] for r in m[1:]]) for c in range(len(m)))
print("det", det([list((1, 1, 1, 1))] + [list(v) for v in V]))
# 3. drift inequalities
worst = 0
for k in range(3):
    for i, sg in ((2 * k, 1), (2 * k + 1, -1)):
        u = U[i]
        for j in ALIVE:
            assert u[j] >= 1
            for a in letters(j, k, sg):
                lhs = sum(u[a * j - D + r] for r in range(a)) * Z ** (sg * dot(V[k], a))
                rhs = a * LAM ** sum(EXP[a]) * u[j]
                assert lhs <= rhs, (i, j, a)
                worst = max(worst, lhs / rhs)
print("drift ok, worst ratio", float(worst), "checks ok")
# 4. the letters are in A
A = {2, 3}
for _ in range(4): A |= {a * b - 1 for a, b in product(A, A) if a != b and a * b < 100}
assert {2, 3, 5, 9, 14, 17} <= A
# 5. signed increments lie in [-10, 10]
assert all(abs(dot(v, a)) <= 10 for v in V for a in EXP)
print("all ok")
