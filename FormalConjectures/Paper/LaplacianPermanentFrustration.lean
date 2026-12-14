/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import FormalConjecturesUtil

/-!
# The Laplacian permanent frustration conjecture

*Reference:*
* [Ma26] Maciejewski, T. (2026). *Laplacian permanent frustration and extremal clique partitions
  of weighted graphs.* Preprint, [doi:10.5281/zenodo.25205728](https://doi.org/10.5281/zenodo.25205728).
-/

@[expose] public section

noncomputable section

namespace LaplacianPermanentFrustration

/-- An **admissible weight matrix** on $n$ vertices is a symmetric real $n \times n$ matrix with
zero diagonal, nonnegative entries, and strictly positive row sums $d_i = \sum_j W_{i,j} > 0$. -/
def IsAdmissibleWeightMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  W.IsSymm ∧ (∀ i, W i i = 0) ∧ (∀ i j, 0 ≤ W i j) ∧ (∀ i, 0 < ∑ j, W i j)

/-- The diagonal degree matrix $D = \operatorname{diag}(d_1, \dots, d_n)$ of $W$. -/
def degreeMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ ∑ j, W i j

/-- The combinatorial Laplacian $L(W) = D - W$. -/
def laplacian {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  degreeMatrix W - W

/-- The signless Laplacian $Q(W) = D + W$. -/
def signlessLaplacian {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  degreeMatrix W + W

/-- The unit complete-graph weight matrix $J_n - I_n$ on $n$ vertices. -/
def unitCliqueWeight (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ if i = j then 0 else 1

/-- The conjectured extremal clique-partition lower bound $f(n)$ for $n \ge 2$:
$f(2) = 1$, and for $n = 3q + r \ge 3$ ($q \ge 1$, $r \in \{0, 1, 2\}$),
$f(3q) = (3/4)^q$, $f(3q + 1) = \frac{5}{7}(3/4)^{q-1}$, and
$f(3q + 2) = \frac{185}{276}(3/4)^{q-1}$ [Ma26, Equation (2)]. -/
def frustrationFloor (n : ℕ) : ℝ :=
  if n < 3 then 1
  else if n % 3 = 0 then (3 / 4 : ℝ) ^ (n / 3)
  else if n % 3 = 1 then (5 / 7 : ℝ) * (3 / 4 : ℝ) ^ (n / 3 - 1)
  else (185 / 276 : ℝ) * (3 / 4 : ℝ) ^ (n / 3 - 1)

/--
**The Laplacian permanent frustration conjecture** (Maciejewski [Ma26, Conjecture 1.1]).

For every admissible weighted graph $G = (V, W)$ on $n \ge 2$ vertices with degree matrix $D$,
$$\operatorname{per}(D - W) \ge f(n)\,\operatorname{per}(D + W),$$
where $f(n)$ is the extremal $\{K_3, K_4, K_5\}$ clique-partition product `frustrationFloor n`.
-/
@[category research open, AMS 5 15]
theorem laplacian_permanent_frustration_conjecture {n : ℕ} (hn : 2 ≤ n)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsAdmissibleWeightMatrix W) :
    frustrationFloor n * (signlessLaplacian W).permanent ≤ (laplacian W).permanent := by
  sorry

/--
**Universal exponential lower bound** (Maciejewski [Ma26, Conjecture 1.1]).

Every admissible weighted graph on $n \ge 2$ vertices satisfies
$$\frac{\operatorname{per}(D - W)}{\operatorname{per}(D + W)} \ge \left(\frac{3}{4}\right)^{n/3}.$$
-/
@[category research open, AMS 5 15]
theorem laplacian_permanent_frustration_conjecture.variants.exponential_floor {n : ℕ} (hn : 2 ≤ n)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsAdmissibleWeightMatrix W) :
    (3 / 4 : ℝ) ^ ((n : ℝ) / 3) * (signlessLaplacian W).permanent ≤
      (laplacian W).permanent := by
  sorry

/--
**Weighted order $n = 3$** (Maciejewski [Ma26, Theorem 2(1)]).

Every admissible weighted graph on $3$ vertices satisfies
$4\,\operatorname{per}(D - W) \ge 3\,\operatorname{per}(D + W)$, with equality if and only if
all three edge weights are equal.
-/
@[category research solved, AMS 5 15]
theorem laplacian_permanent_frustration_conjecture.variants.n3
    (W : Matrix (Fin 3) (Fin 3) ℝ) (hW : IsAdmissibleWeightMatrix W) :
    (3 / 4 : ℝ) * (signlessLaplacian W).permanent ≤ (laplacian W).permanent := by
  sorry

/--
**Weighted order $n = 4$** (Maciejewski [Ma26, Theorem 3(1)]).

Every admissible weighted graph on $4$ vertices satisfies
$7\,\operatorname{per}(D - W) \ge 5\,\operatorname{per}(D + W)$, with equality if and only if
all six edge weights are equal.
-/
@[category research solved, AMS 5 15]
theorem laplacian_permanent_frustration_conjecture.variants.n4
    (W : Matrix (Fin 4) (Fin 4) ℝ) (hW : IsAdmissibleWeightMatrix W) :
    (5 / 7 : ℝ) * (signlessLaplacian W).permanent ≤ (laplacian W).permanent := by
  sorry

/-- The unit complete graph on $3$ vertices is admissible and attains the $3 / 4$ bound with
$\operatorname{per}(D - W) = 12$ and $\operatorname{per}(D + W) = 16$. -/
@[category test, AMS 5 15]
theorem laplacian_permanent_frustration_conjecture.variants.unitClique_three :
    IsAdmissibleWeightMatrix (unitCliqueWeight 3) ∧
    (laplacian (unitCliqueWeight 3)).permanent = 12 ∧
    (signlessLaplacian (unitCliqueWeight 3)).permanent = 16 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [unitCliqueWeight]
  · intro i; simp [unitCliqueWeight]
  · intro i j; by_cases h : i = j <;> simp [unitCliqueWeight, h]
  · intro i; fin_cases i <;> simp [Fin.sum_univ_three, unitCliqueWeight]
  · have hL : laplacian (unitCliqueWeight 3) =
        fun i j : Fin 3 ↦ ((if i = j then (2 : ℤ) else -1 : ℤ) : ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [laplacian, degreeMatrix, unitCliqueWeight, Matrix.diagonal, Fin.sum_univ_three] <;>
        norm_num
    have hZ : (Matrix.of fun i j : Fin 3 ↦ if i = j then (2 : ℤ) else -1).permanent = 12 := by
      decide
    rw [hL]
    simpa [Matrix.permanent] using congrArg ((↑) : ℤ → ℝ) hZ
  · have hQ : signlessLaplacian (unitCliqueWeight 3) =
        fun i j : Fin 3 ↦ ((if i = j then (2 : ℤ) else 1 : ℤ) : ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [signlessLaplacian, degreeMatrix, unitCliqueWeight, Matrix.diagonal,
          Fin.sum_univ_three] <;>
        norm_num
    have hZ : (Matrix.of fun i j : Fin 3 ↦ if i = j then (2 : ℤ) else 1).permanent = 16 := by
      decide
    rw [hQ]
    simpa [Matrix.permanent] using congrArg ((↑) : ℤ → ℝ) hZ

/-- Values of `frustrationFloor` for $2 \le n \le 7$. -/
@[category test, AMS 5 15]
theorem laplacian_permanent_frustration_conjecture.variants.floor_values :
    frustrationFloor 2 = 1 ∧
    frustrationFloor 3 = 3 / 4 ∧
    frustrationFloor 4 = 5 / 7 ∧
    frustrationFloor 5 = 185 / 276 ∧
    frustrationFloor 6 = 9 / 16 ∧
    frustrationFloor 7 = 15 / 28 := by
  unfold frustrationFloor
  norm_num

end LaplacianPermanentFrustration
