import LCMProof
import FormalConjecturesForMathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Erdos677Research

/-!
# Length `k = 6` Exact Reduction to Four Minimal Elliptic Curves and Classification Bridge

This module formalizes against the official `Finset.lcmInterval` definition:
1. The exact mod-20 defect formula for `Finset.lcmInterval n 6`:
   `12 * dSix n * Finset.lcmInterval n 6 = (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)`,
   where `dSix n ∈ {1, 2, 5, 10}` depends only on `(n % 4, n % 5)`.
2. The exact centered cubic equation `b * polySix V = a * polySix U` with `U = (2*n + 7)^2`,
   `V = (2*m + 7)^2`, and `(a, b) ∈ {(2, 1), (5, 1), (5, 2), (10, 1)}`.
3. Exact polynomial ring identities verifying the birational maps from all four cubic curves onto
   their globally minimal Weierstrass elliptic models:
   - `E_{2/1}:  y^2 = x^3 - x^2 - 65*x + 261`
   - `E_{5/1}:  y^2 = x^3 - x^2 - 408*x + 6912`
   - `E_{5/2}:  y^2 = x^3 + x^2 - 1633*x + 32963`
   - `E_{10/1}: y^2 = x^3 + x^2 - 1633*x + 97763`
4. Exact conditional classification (`erdos677_k6_classify_of_integral_lists`) and disjointness
   (`erdos677_k6_of_integral_lists`): assuming the four finite integer-point classifications
   certified unconditionally by 2-descent, Voronoi unit/class-group certification, saturation,
   David (1995) Theorem 2.1, and 650-digit exact LLL reduction in `certify_k6_complete.py`, the
   ONLY collisions `Finset.lcmInterval m 6 = Finset.lcmInterval n 6` with `n < m` are the three
   overlapping pairs `(3, 4), (5, 6), (13, 15)`, and in particular there are NO disjoint collisions
   (`m ≥ n + 6`).
-/

def polySix (U : ℤ) : ℤ := (U - 1) * (U - 9) * (U - 25)

/-- Reduced mod-20 defect `dSix n = P(n, 6) / (12 * M(n, 6)) ∈ {1, 2, 5, 10}`. -/
def dSix (n : ℕ) : ℕ :=
  (if n % 4 < 2 then 1 else 2) * (if n % 5 = 4 then 5 else 1)

lemma dSix_pos (n : ℕ) : 0 < dSix n := by
  unfold dSix
  split_ifs <;> omega

lemma dSix_cases (n : ℕ) : dSix n = 1 ∨ dSix n = 2 ∨ dSix n = 5 ∨ dSix n = 10 := by
  unfold dSix
  split_ifs <;> decide

lemma Ioc_add_six (n : ℕ) :
    Finset.Ioc n (n + 6) = {n + 1, n + 2, n + 3, n + 4, n + 5, n + 6} := by
  ext x
  simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma prod_six_ne_zero (n : ℕ) :
    (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) ≠ 0 := by
  positivity

private lemma lcmInterval_six_ne_zero (n : ℕ) : Finset.lcmInterval n 6 ≠ 0 := by
  unfold Finset.lcmInterval
  rw [Finset.lcm_ne_zero_iff]
  intro a ha
  have h := (Finset.mem_Ioc.mp ha).1
  change a ≠ 0
  omega

private lemma factorization_lcmInterval_six (n p : ℕ) :
    (Finset.lcmInterval n 6).factorization p =
      max ((n + 1).factorization p)
        (max ((n + 2).factorization p)
          (max ((n + 3).factorization p)
            (max ((n + 4).factorization p)
              (max ((n + 5).factorization p) ((n + 6).factorization p))))) := by
  unfold Finset.lcmInterval
  have hnz : ∀ a ∈ Finset.Ioc n (n + 6), id a ≠ 0 := by
    intro a ha
    have := (Finset.mem_Ioc.mp ha).1
    change a ≠ 0; omega
  rw [Finset.factorization_lcm hnz, Ioc_add_six]
  simp only [Finset.sup_insert, Finset.sup_singleton]
  rfl

private lemma factorization_prod_six (n p : ℕ) :
    ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)).factorization p =
      (n + 1).factorization p + (n + 2).factorization p + (n + 3).factorization p +
      (n + 4).factorization p + (n + 5).factorization p + (n + 6).factorization p := by
  repeat rw [Nat.factorization_mul (by positivity) (by positivity)]
  simp [Finsupp.add_apply]

private lemma fac_zero_of_not_dvd {a p : ℕ} (h : ¬ p ∣ a) : a.factorization p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd h

private lemma fac_ge_one {a p : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hd : p ∣ a) :
    1 ≤ a.factorization p := by
  have := (Nat.factorization_le_iff_dvd hp.ne_zero ha).mpr hd p
  simpa [hp.factorization] using this

private lemma fac_ge_two {a p : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hd : p ^ 2 ∣ a) :
    2 ≤ a.factorization p := by
  have := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) ha).mpr hd p
  simpa [hp.factorization_pow] using this

private lemma fac_eq_one {a p : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (hd1 : p ∣ a) (hd2 : ¬ p ^ 2 ∣ a) : a.factorization p = 1 := by
  have hge := fac_ge_one hp ha hd1
  by_contra hne
  have h2 : 2 ≤ a.factorization p := by omega
  exact hd2 ((Nat.pow_dvd_pow p h2).trans (Nat.ordProj_dvd a p))

private lemma fac_eq_two {a p : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (hd2 : p ^ 2 ∣ a) (hd3 : ¬ p ^ 3 ∣ a) : a.factorization p = 2 := by
  have hge := fac_ge_two hp ha hd2
  by_contra hne
  have h3 : 3 ≤ a.factorization p := by omega
  exact hd3 ((Nat.pow_dvd_pow p h3).trans (Nat.ordProj_dvd a p))

private lemma lcmInterval_six_val_p2 (n : ℕ) :
    (12 * dSix n * Finset.lcmInterval n 6).factorization 2 =
      ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)).factorization 2 := by
  have hp2 : Nat.Prime 2 := by decide
  rw [Nat.factorization_mul (by have := dSix_pos n; positivity) (lcmInterval_six_ne_zero n),
      Nat.factorization_mul (by decide) (Nat.ne_of_gt (dSix_pos n)),
      Finsupp.add_apply, Finsupp.add_apply, factorization_lcmInterval_six, factorization_prod_six]
  have h12 : (12 : ℕ).factorization 2 = 2 := by
    have : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
    rw [this, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        hp2.factorization_pow, fac_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
    simp
  have hd_val : (dSix n).factorization 2 = if n % 4 < 2 then 0 else 1 := by
    unfold dSix
    have hcop5 : ¬ 2 ∣ (if n % 5 = 4 then 5 else 1) := by split_ifs <;> decide
    have hpos5 : (if n % 5 = 4 then 5 else 1) ≠ 0 := by split_ifs <;> decide
    have hpos2 : (if n % 4 < 2 then 1 else 2) ≠ 0 := by split_ifs <;> decide
    rw [Nat.factorization_mul hpos2 hpos5, Finsupp.add_apply,
        fac_zero_of_not_dvd hcop5, add_zero]
    split_ifs
    · simp
    · simp [hp2.factorization]
  rw [h12, hd_val]
  have hrem : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
              n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rcases hrem with hr | hr | hr | hr | hr | hr | hr | hr
  · -- n ≡ 0 (8): v2 = (0, 1, 0, 2, 0, 1)
    have v1 : (n + 1).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    have v2 : (n + 2).factorization 2 = 1 := fac_eq_one hp2 (by omega) (by omega) (by omega)
    have v3 : (n + 3).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    have v4 : (n + 4).factorization 2 = 2 := fac_eq_two hp2 (by omega) (by omega) (by omega)
    have v5 : (n + 5).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    have v6 : (n + 6).factorization 2 = 1 := fac_eq_one hp2 (by omega) (by omega) (by omega)
    rw [v1, v2, v3, v4, v5, v6]; split_ifs <;> omega
  · -- n ≡ 1 (8): v2 = (1, 0, 2, 0, 1, 0)
    have v1 : (n + 1).factorization 2 = 1 := fac_eq_one hp2 (by omega) (by omega) (by omega)
    have v2 : (n + 2).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    have v3 : (n + 3).factorization 2 = 2 := fac_eq_two hp2 (by omega) (by omega) (by omega)
    have v4 : (n + 4).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    have v5 : (n + 5).factorization 2 = 1 := fac_eq_one hp2 (by omega) (by omega) (by omega)
    have v6 : (n + 6).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    rw [v1, v2, v3, v4, v5, v6]; split_ifs <;> omega
  · -- n ≡ 2 (8): v2 = (0, 2, 0, 1, 0, ≥3)
    have v1 : (n + 1).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    have v2 : (n + 2).factorization 2 = 2 := fac_eq_two hp2 (by omega) (by omega) (by omega)
    have v3 : (n + 3).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    have v4 : (n + 4).factorization 2 = 1 := fac_eq_one hp2 (by omega) (by omega) (by omega)
    have v5 : (n + 5).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    have v6 : 2 ≤ (n + 6).factorization 2 := fac_ge_two hp2 (by omega) (by omega)
    rw [v1, v2, v3, v4, v5]; split_ifs <;> omega
  · -- n ≡ 3 (8): v2 = (2, 0, 1, 0, ≥3, 0)
    have v1 : (n + 1).factorization 2 = 2 := fac_eq_two hp2 (by omega) (by omega) (by omega)
    have v2 : (n + 2).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    have v3 : (n + 3).factorization 2 = 1 := fac_eq_one hp2 (by omega) (by omega) (by omega)
    have v4 : (n + 4).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    have v5 : 2 ≤ (n + 5).factorization 2 := fac_ge_two hp2 (by omega) (by omega)
    have v6 : (n + 6).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    rw [v1, v2, v3, v4, v6]; split_ifs <;> omega
  · -- n ≡ 4 (8): v2 = (0, 1, 0, ≥3, 0, 1)
    have v1 : (n + 1).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    have v2 : (n + 2).factorization 2 = 1 := fac_eq_one hp2 (by omega) (by omega) (by omega)
    have v3 : (n + 3).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    have v4 : 2 ≤ (n + 4).factorization 2 := fac_ge_two hp2 (by omega) (by omega)
    have v5 : (n + 5).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    have v6 : (n + 6).factorization 2 = 1 := fac_eq_one hp2 (by omega) (by omega) (by omega)
    rw [v1, v2, v3, v5, v6]; split_ifs <;> omega
  · -- n ≡ 5 (8): v2 = (1, 0, ≥3, 0, 1, 0)
    have v1 : (n + 1).factorization 2 = 1 := fac_eq_one hp2 (by omega) (by omega) (by omega)
    have v2 : (n + 2).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    have v3 : 2 ≤ (n + 3).factorization 2 := fac_ge_two hp2 (by omega) (by omega)
    have v4 : (n + 4).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    have v5 : (n + 5).factorization 2 = 1 := fac_eq_one hp2 (by omega) (by omega) (by omega)
    have v6 : (n + 6).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    rw [v1, v2, v4, v5, v6]; split_ifs <;> omega
  · -- n ≡ 6 (8): v2 = (0, ≥3, 0, 1, 0, 2)
    have v1 : (n + 1).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    have v2 : 2 ≤ (n + 2).factorization 2 := fac_ge_two hp2 (by omega) (by omega)
    have v3 : (n + 3).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    have v4 : (n + 4).factorization 2 = 1 := fac_eq_one hp2 (by omega) (by omega) (by omega)
    have v5 : (n + 5).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    have v6 : (n + 6).factorization 2 = 2 := fac_eq_two hp2 (by omega) (by omega) (by omega)
    rw [v1, v3, v4, v5, v6]; split_ifs <;> omega
  · -- n ≡ 7 (8): v2 = (≥3, 0, 1, 0, 2, 0)
    have v1 : 2 ≤ (n + 1).factorization 2 := fac_ge_two hp2 (by omega) (by omega)
    have v2 : (n + 2).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    have v3 : (n + 3).factorization 2 = 1 := fac_eq_one hp2 (by omega) (by omega) (by omega)
    have v4 : (n + 4).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    have v5 : (n + 5).factorization 2 = 2 := fac_eq_two hp2 (by omega) (by omega) (by omega)
    have v6 : (n + 6).factorization 2 = 0 := fac_zero_of_not_dvd (by omega)
    rw [v2, v3, v4, v5, v6]; split_ifs <;> omega

private lemma lcmInterval_six_val_p3 (n : ℕ) :
    (12 * dSix n * Finset.lcmInterval n 6).factorization 3 =
      ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)).factorization 3 := by
  have hp3 : Nat.Prime 3 := by decide
  rw [Nat.factorization_mul (by have := dSix_pos n; positivity) (lcmInterval_six_ne_zero n),
      Nat.factorization_mul (by decide) (Nat.ne_of_gt (dSix_pos n)),
      Finsupp.add_apply, Finsupp.add_apply, factorization_lcmInterval_six, factorization_prod_six]
  have h12 : (12 : ℕ).factorization 3 = 1 := by
    have : (12 : ℕ) = 4 * 3 := by norm_num
    rw [this, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        fac_zero_of_not_dvd (by decide : ¬ 3 ∣ 4), hp3.factorization]
    simp
  have hd_val : (dSix n).factorization 3 = 0 := by
    apply fac_zero_of_not_dvd
    rcases dSix_cases n with h | h | h | h <;> rw [h] <;> decide
  rw [h12, hd_val, add_zero]
  have hrem : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨
              n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rcases hrem with hr | hr | hr | hr | hr | hr | hr | hr | hr
  · have v1 : (n + 1).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v2 : (n + 2).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v3 : (n + 3).factorization 3 = 1 := fac_eq_one hp3 (by omega) (by omega) (by omega)
    have v4 : (n + 4).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v5 : (n + 5).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v6 : (n + 6).factorization 3 = 1 := fac_eq_one hp3 (by omega) (by omega) (by omega)
    rw [v1, v2, v3, v4, v5, v6]; omega
  · have v1 : (n + 1).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v2 : (n + 2).factorization 3 = 1 := fac_eq_one hp3 (by omega) (by omega) (by omega)
    have v3 : (n + 3).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v4 : (n + 4).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v5 : (n + 5).factorization 3 = 1 := fac_eq_one hp3 (by omega) (by omega) (by omega)
    have v6 : (n + 6).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    rw [v1, v2, v3, v4, v5, v6]; omega
  · have v1 : (n + 1).factorization 3 = 1 := fac_eq_one hp3 (by omega) (by omega) (by omega)
    have v2 : (n + 2).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v3 : (n + 3).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v4 : (n + 4).factorization 3 = 1 := fac_eq_one hp3 (by omega) (by omega) (by omega)
    have v5 : (n + 5).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v6 : (n + 6).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    rw [v1, v2, v3, v4, v5, v6]; omega
  · have v1 : (n + 1).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v2 : (n + 2).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v3 : (n + 3).factorization 3 = 1 := fac_eq_one hp3 (by omega) (by omega) (by omega)
    have v4 : (n + 4).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v5 : (n + 5).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v6 : 2 ≤ (n + 6).factorization 3 := fac_ge_two hp3 (by omega) (by omega)
    rw [v1, v2, v3, v4, v5]; omega
  · have v1 : (n + 1).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v2 : (n + 2).factorization 3 = 1 := fac_eq_one hp3 (by omega) (by omega) (by omega)
    have v3 : (n + 3).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v4 : (n + 4).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v5 : 2 ≤ (n + 5).factorization 3 := fac_ge_two hp3 (by omega) (by omega)
    have v6 : (n + 6).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    rw [v1, v2, v3, v4, v6]; omega
  · have v1 : (n + 1).factorization 3 = 1 := fac_eq_one hp3 (by omega) (by omega) (by omega)
    have v2 : (n + 2).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v3 : (n + 3).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v4 : 2 ≤ (n + 4).factorization 3 := fac_ge_two hp3 (by omega) (by omega)
    have v5 : (n + 5).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v6 : (n + 6).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    rw [v1, v2, v3, v5, v6]; omega
  · have v1 : (n + 1).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v2 : (n + 2).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v3 : 2 ≤ (n + 3).factorization 3 := fac_ge_two hp3 (by omega) (by omega)
    have v4 : (n + 4).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v5 : (n + 5).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v6 : (n + 6).factorization 3 = 1 := fac_eq_one hp3 (by omega) (by omega) (by omega)
    rw [v1, v2, v4, v5, v6]; omega
  · have v1 : (n + 1).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v2 : 2 ≤ (n + 2).factorization 3 := fac_ge_two hp3 (by omega) (by omega)
    have v3 : (n + 3).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v4 : (n + 4).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v5 : (n + 5).factorization 3 = 1 := fac_eq_one hp3 (by omega) (by omega) (by omega)
    have v6 : (n + 6).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    rw [v1, v3, v4, v5, v6]; omega
  · have v1 : 2 ≤ (n + 1).factorization 3 := fac_ge_two hp3 (by omega) (by omega)
    have v2 : (n + 2).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v3 : (n + 3).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v4 : (n + 4).factorization 3 = 1 := fac_eq_one hp3 (by omega) (by omega) (by omega)
    have v5 : (n + 5).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    have v6 : (n + 6).factorization 3 = 0 := fac_zero_of_not_dvd (by omega)
    rw [v2, v3, v4, v5, v6]; omega

private lemma lcmInterval_six_val_p5 (n : ℕ) :
    (12 * dSix n * Finset.lcmInterval n 6).factorization 5 =
      ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)).factorization 5 := by
  have hp5 : Nat.Prime 5 := by decide
  rw [Nat.factorization_mul (by have := dSix_pos n; positivity) (lcmInterval_six_ne_zero n),
      Nat.factorization_mul (by decide) (Nat.ne_of_gt (dSix_pos n)),
      Finsupp.add_apply, Finsupp.add_apply, factorization_lcmInterval_six, factorization_prod_six]
  have h12 : (12 : ℕ).factorization 5 = 0 := fac_zero_of_not_dvd (by decide)
  have hd_val : (dSix n).factorization 5 = if n % 5 = 4 then 1 else 0 := by
    unfold dSix
    have hcop2 : ¬ 5 ∣ (if n % 4 < 2 then 1 else 2) := by split_ifs <;> decide
    have hpos2 : (if n % 4 < 2 then 1 else 2) ≠ 0 := by split_ifs <;> decide
    have hpos5 : (if n % 5 = 4 then 5 else 1) ≠ 0 := by split_ifs <;> decide
    rw [Nat.factorization_mul hpos2 hpos5, Finsupp.add_apply,
        fac_zero_of_not_dvd hcop2, zero_add]
    split_ifs
    · simp [hp5.factorization]
    · simp
  rw [h12, zero_add, hd_val]
  by_cases h5 : n % 5 = 4
  · simp only [h5, ↓reduceIte]
    have v2 : (n + 2).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
    have v3 : (n + 3).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
    have v4 : (n + 4).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
    have v5 : (n + 5).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
    rw [v2, v3, v4, v5]
    by_cases h25 : 25 ∣ n + 1
    · have g1 : 2 ≤ (n + 1).factorization 5 := fac_ge_two hp5 (by omega) h25
      have g6 : (n + 6).factorization 5 = 1 := fac_eq_one hp5 (by omega) (by omega) (by omega)
      rw [g6]; omega
    · have g1 : (n + 1).factorization 5 = 1 := fac_eq_one hp5 (by omega) (by omega) h25
      have g6 : 1 ≤ (n + 6).factorization 5 := fac_ge_one hp5 (by omega) (by omega)
      rw [g1]; omega
  · simp only [h5, ↓reduceIte, zero_add]
    have hrem : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 := by omega
    rcases hrem with hr | hr | hr | hr
    · have v1 : (n + 1).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
      have v2 : (n + 2).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
      have v3 : (n + 3).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
      have v4 : (n + 4).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
      have v6 : (n + 6).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
      rw [v1, v2, v3, v4, v6]; omega
    · have v1 : (n + 1).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
      have v2 : (n + 2).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
      have v3 : (n + 3).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
      have v5 : (n + 5).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
      have v6 : (n + 6).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
      rw [v1, v2, v3, v5, v6]; omega
    · have v1 : (n + 1).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
      have v2 : (n + 2).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
      have v4 : (n + 4).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
      have v5 : (n + 5).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
      have v6 : (n + 6).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
      rw [v1, v2, v4, v5, v6]; omega
    · have v1 : (n + 1).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
      have v3 : (n + 3).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
      have v4 : (n + 4).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
      have v5 : (n + 5).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
      have v6 : (n + 6).factorization 5 = 0 := fac_zero_of_not_dvd (by omega)
      rw [v1, v3, v4, v5, v6]; omega

private lemma lcmInterval_six_val_ge7 (n p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    (12 * dSix n * Finset.lcmInterval n 6).factorization p =
      ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)).factorization p := by
  rw [Nat.factorization_mul (by have := dSix_pos n; positivity) (lcmInterval_six_ne_zero n),
      Nat.factorization_mul (by decide) (Nat.ne_of_gt (dSix_pos n)),
      Finsupp.add_apply, Finsupp.add_apply, factorization_lcmInterval_six, factorization_prod_six]
  have h12 : ¬ p ∣ 12 := by
    intro hd; have hle := Nat.le_of_dvd (by decide) hd
    have hcases : p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hd (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hd (by decide)
    · exact absurd hp (by decide)
  have hd_nd : ¬ p ∣ dSix n := by
    intro hd
    have hle := Nat.le_of_dvd (dSix_pos n) hd
    rcases dSix_cases n with h | h | h | h
    · rw [h] at hle; omega
    · rw [h] at hle; omega
    · rw [h] at hle; omega
    · rw [h] at hd hle
      have hcases : p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact absurd hd (by decide)
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
  rw [fac_zero_of_not_dvd h12, fac_zero_of_not_dvd hd_nd, zero_add, zero_add]
  have hpair : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 6 → ¬ (p ∣ n + i ∧ p ∣ n + j) := by
    intro i j hi hij hj ⟨h1, h2⟩
    have hsub : p ∣ (n + j) - (n + i) := Nat.dvd_sub h2 h1
    have hpos : 0 < (n + j) - (n + i) := by omega
    have hle := Nat.le_of_dvd hpos hsub
    omega
  by_cases d1 : p ∣ n + 1
  · have v2 : (n + 2).factorization p = 0 := fac_zero_of_not_dvd (fun h => hpair 1 2 (by omega) (by omega) (by omega) ⟨d1, h⟩)
    have v3 : (n + 3).factorization p = 0 := fac_zero_of_not_dvd (fun h => hpair 1 3 (by omega) (by omega) (by omega) ⟨d1, h⟩)
    have v4 : (n + 4).factorization p = 0 := fac_zero_of_not_dvd (fun h => hpair 1 4 (by omega) (by omega) (by omega) ⟨d1, h⟩)
    have v5 : (n + 5).factorization p = 0 := fac_zero_of_not_dvd (fun h => hpair 1 5 (by omega) (by omega) (by omega) ⟨d1, h⟩)
    have v6 : (n + 6).factorization p = 0 := fac_zero_of_not_dvd (fun h => hpair 1 6 (by omega) (by omega) (by omega) ⟨d1, h⟩)
    rw [v2, v3, v4, v5, v6]; omega
  · have v1 : (n + 1).factorization p = 0 := fac_zero_of_not_dvd d1
    by_cases d2 : p ∣ n + 2
    · have v3 : (n + 3).factorization p = 0 := fac_zero_of_not_dvd (fun h => hpair 2 3 (by omega) (by omega) (by omega) ⟨d2, h⟩)
      have v4 : (n + 4).factorization p = 0 := fac_zero_of_not_dvd (fun h => hpair 2 4 (by omega) (by omega) (by omega) ⟨d2, h⟩)
      have v5 : (n + 5).factorization p = 0 := fac_zero_of_not_dvd (fun h => hpair 2 5 (by omega) (by omega) (by omega) ⟨d2, h⟩)
      have v6 : (n + 6).factorization p = 0 := fac_zero_of_not_dvd (fun h => hpair 2 6 (by omega) (by omega) (by omega) ⟨d2, h⟩)
      rw [v1, v3, v4, v5, v6]; omega
    · have v2 : (n + 2).factorization p = 0 := fac_zero_of_not_dvd d2
      by_cases d3 : p ∣ n + 3
      · have v4 : (n + 4).factorization p = 0 := fac_zero_of_not_dvd (fun h => hpair 3 4 (by omega) (by omega) (by omega) ⟨d3, h⟩)
        have v5 : (n + 5).factorization p = 0 := fac_zero_of_not_dvd (fun h => hpair 3 5 (by omega) (by omega) (by omega) ⟨d3, h⟩)
        have v6 : (n + 6).factorization p = 0 := fac_zero_of_not_dvd (fun h => hpair 3 6 (by omega) (by omega) (by omega) ⟨d3, h⟩)
        rw [v1, v2, v4, v5, v6]; omega
      · have v3 : (n + 3).factorization p = 0 := fac_zero_of_not_dvd d3
        by_cases d4 : p ∣ n + 4
        · have v5 : (n + 5).factorization p = 0 := fac_zero_of_not_dvd (fun h => hpair 4 5 (by omega) (by omega) (by omega) ⟨d4, h⟩)
          have v6 : (n + 6).factorization p = 0 := fac_zero_of_not_dvd (fun h => hpair 4 6 (by omega) (by omega) (by omega) ⟨d4, h⟩)
          rw [v1, v2, v3, v5, v6]; omega
        · have v4 : (n + 4).factorization p = 0 := fac_zero_of_not_dvd d4
          by_cases d5 : p ∣ n + 5
          · have v6 : (n + 6).factorization p = 0 := fac_zero_of_not_dvd (fun h => hpair 5 6 (by omega) (by omega) (by omega) ⟨d5, h⟩)
            rw [v1, v2, v3, v4, v6]; omega
          · have v5 : (n + 5).factorization p = 0 := fac_zero_of_not_dvd d5
            rw [v1, v2, v3, v4, v5]; omega

/-- Exact defect identity for length `k = 6`:
`12 * dSix n * Finset.lcmInterval n 6 = (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)`. -/
theorem lcmInterval_six_exact (n : ℕ) :
    12 * dSix n * Finset.lcmInterval n 6 =
      (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) := by
  have hneL : 12 * dSix n * Finset.lcmInterval n 6 ≠ 0 := by
    have := dSix_pos n
    have := lcmInterval_six_ne_zero n
    positivity
  apply Nat.eq_of_factorization_eq hneL (prod_six_ne_zero n)
  intro p
  by_cases hp : p.Prime
  · by_cases h2 : p = 2
    · subst h2; exact lcmInterval_six_val_p2 n
    · by_cases h3 : p = 3
      · subst h3; exact lcmInterval_six_val_p3 n
      · by_cases h5 : p = 5
        · subst h5; exact lcmInterval_six_val_p5 n
        · have hp7 : 7 ≤ p := by
            have := hp.two_le
            have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
            have h6 : p ≠ 6 := fun h => by subst h; exact absurd hp (by decide)
            omega
          exact lcmInterval_six_val_ge7 n p hp hp7
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Polynomial identity relating `64 * P(n, 6)` to `polySix ((2*n + 7)^2)`. -/
theorem sixtyfour_mul_prod_six_eq_polySix (n : ℕ) :
    64 * (((n : ℤ) + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)) =
      polySix ((2 * (n : ℤ) + 7) ^ 2) := by
  unfold polySix
  ring

/-- Exact reduction of any length-6 LCM collision `n < m` to one of four cubic curves. -/
theorem lcmInterval_six_eq_implies_cubic {n m : ℕ}
    (hnm : n < m) (heq : Finset.lcmInterval m 6 = Finset.lcmInterval n 6) :
    let U : ℤ := (2 * (n : ℤ) + 7) ^ 2
    let V : ℤ := (2 * (m : ℤ) + 7) ^ 2
    polySix V = 2 * polySix U ∨
    polySix V = 5 * polySix U ∨
    2 * polySix V = 5 * polySix U ∨
    polySix V = 10 * polySix U := by
  dsimp only
  have hLn := lcmInterval_six_exact n
  have hLm := lcmInterval_six_exact m
  have hMpos : 0 < Finset.lcmInterval n 6 := Nat.pos_of_ne_zero (lcmInterval_six_ne_zero n)
  have hprod_lt :
      (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) <
      (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) := by
    have h1 : n + 1 < m + 1 := by omega
    have h2 : n + 2 < m + 2 := by omega
    have h3 : n + 3 < m + 3 := by omega
    have h4 : n + 4 < m + 4 := by omega
    have h5 : n + 5 < m + 5 := by omega
    have h6 : n + 6 < m + 6 := by omega
    have h12 : (n + 1) * (n + 2) < (m + 1) * (m + 2) :=
      Nat.mul_lt_mul_of_lt_of_le h1 (Nat.le_of_lt h2) (by positivity)
    have h123 : (n + 1) * (n + 2) * (n + 3) < (m + 1) * (m + 2) * (m + 3) :=
      Nat.mul_lt_mul_of_lt_of_le h12 (Nat.le_of_lt h3) (by positivity)
    have h1234 : (n + 1) * (n + 2) * (n + 3) * (n + 4) < (m + 1) * (m + 2) * (m + 3) * (m + 4) :=
      Nat.mul_lt_mul_of_lt_of_le h123 (Nat.le_of_lt h4) (by positivity)
    have h12345 : (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) <
                  (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) :=
      Nat.mul_lt_mul_of_lt_of_le h1234 (Nat.le_of_lt h5) (by positivity)
    exact Nat.mul_lt_mul_of_lt_of_le h12345 (Nat.le_of_lt h6) (by positivity)
  have hd_lt : dSix n < dSix m := by
    rw [heq] at hLm
    nlinarith
  have hcross_nat :
      dSix n * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) =
      dSix m * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)) := by
    rw [← hLn, ← hLm, heq]
    ring
  have hcross_int :
      (dSix n : ℤ) * polySix ((2 * (m : ℤ) + 7) ^ 2) =
      (dSix m : ℤ) * polySix ((2 * (n : ℤ) + 7) ^ 2) := by
    rw [← sixtyfour_mul_prod_six_eq_polySix m, ← sixtyfour_mul_prod_six_eq_polySix n]
    have hcast :
        ((dSix n : ℤ) * (((m : ℤ) + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6))) =
        ((dSix m : ℤ) * (((n : ℤ) + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))) := by
      exact_mod_cast hcross_nat
    linarith
  rcases dSix_cases n with hn | hn | hn | hn <;>
    rcases dSix_cases m with hm | hm | hm | hm <;>
    (rw [hn, hm] at hd_lt hcross_int; omega)

/-!
### Exact Weierstrass Birational Map Identities

For each of the four cubic curves `b * polySix V = a * polySix U`, clearing the denominators
`(U - V)^2` for `x(U, V)` and `(U - V)^3` for `y(U, V)` yields exact ring identities in `ℤ[U, V]`
mapping every affine point with `U ≠ V` onto the corresponding globally minimal Weierstrass curve.
-/

theorem weierstrass_map_r2 (U V : ℤ) (h : polySix V = 2 * polySix U) :
    let D := U - V
    let Px := 17*U^2 - 10*U*V - 120*U - V^2 + 60*V + 54
    let Py := 66*U^3 - 30*U^2*V - 936*U^2 - 30*U*V^2 + 504*U*V + 3564*U + 12*V^3 + 90*V^2 - 1782*V - 1458
    Py ^ 2 = Px ^ 3 - D ^ 2 * Px ^ 2 - 65 * D ^ 4 * Px + 261 * D ^ 6 := by
  dsimp only
  have hF : polySix V - 2 * polySix U = 0 := by linarith
  have hid :
      (66*U^3 - 30*U^2*V - 936*U^2 - 30*U*V^2 + 504*U*V + 3564*U + 12*V^3 + 90*V^2 - 1782*V - 1458)^2 -
      ((17*U^2 - 10*U*V - 120*U - V^2 + 60*V + 54)^3 -
       (U - V)^2 * (17*U^2 - 10*U*V - 120*U - V^2 + 60*V + 54)^2 -
       65 * (U - V)^4 * (17*U^2 - 10*U*V - 120*U - V^2 + 60*V + 54) +
       261 * (U - V)^6) =
      (-288*U^3 - 144*U^2*V + 5616*U^2 + 504*U*V^2 - 3024*U*V - 21384*U - 180*V^3 - 540*V^2 + 10692*V + 8748) *
      (polySix V - 2 * polySix U) := by
    unfold polySix; ring
  rw [hF, mul_zero] at hid
  linarith

theorem weierstrass_map_r5 (U V : ℤ) (h : polySix V = 5 * polySix U) :
    let D := U - V
    let Px := 132*U^2 - 24*U*V - 1200*U - 12*V^2 + 240*V + 864
    let Py := 1740*U^3 - 300*U^2*V - 29880*U^2 - 300*U*V^2 + 5040*U*V + 142560*U + 12*V^3 + 2952*V^2 - 28512*V - 93312
    Py ^ 2 = Px ^ 3 - D ^ 2 * Px ^ 2 - 408 * D ^ 4 * Px + 6912 * D ^ 6 := by
  dsimp only
  have hF : polySix V - 5 * polySix U = 0 := by linarith
  have hid :
      (1740*U^3 - 300*U^2*V - 29880*U^2 - 300*U*V^2 + 5040*U*V + 142560*U + 12*V^3 + 2952*V^2 - 28512*V - 93312)^2 -
      ((132*U^2 - 24*U*V - 1200*U - 12*V^2 + 240*V + 864)^3 -
       (U - V)^2 * (132*U^2 - 24*U*V - 1200*U - 12*V^2 + 240*V + 864)^2 -
       408 * (U - V)^4 * (132*U^2 - 24*U*V - 1200*U - 12*V^2 + 240*V + 864) +
       6912 * (U - V)^6) =
      (-158400*U^3 + 2880*U^2*V + 2868480*U^2 + 54720*U*V^2 - 483840*U*V - 13685760*U - 9792*V^3 - 283392*V^2 + 2737152*V + 8957952) *
      (polySix V - 5 * polySix U) := by
    unfold polySix; ring
  rw [hF, mul_zero] at hid
  linarith

theorem weierstrass_map_r5_2 (U V : ℤ) (h : 2 * polySix V = 5 * polySix U) :
    let D := U - V
    let Px := 113*U^2 - 46*U*V - 900*U - 13*V^2 + 360*V + 486
    let Py := 1260*U^3 - 450*U^2*V - 19170*U^2 - 450*U*V^2 + 7560*U*V + 80190*U + 126*V^3 + 2376*V^2 - 32076*V - 39366
    Py ^ 2 = Px ^ 3 + D ^ 2 * Px ^ 2 - 1633 * D ^ 4 * Px + 32963 * D ^ 6 := by
  dsimp only
  have hF : 2 * polySix V - 5 * polySix U = 0 := by linarith
  have hid :
      (1260*U^3 - 450*U^2*V - 19170*U^2 - 450*U*V^2 + 7560*U*V + 80190*U + 126*V^3 + 2376*V^2 - 32076*V - 39366)^2 -
      ((113*U^2 - 46*U*V - 900*U - 13*V^2 + 360*V + 486)^3 +
       (U - V)^2 * (113*U^2 - 46*U*V - 900*U - 13*V^2 + 360*V + 486)^2 -
       1633 * (U - V)^4 * (113*U^2 - 46*U*V - 900*U - 13*V^2 + 360*V + 486) +
       32963 * (U - V)^6) =
      (-56700*U^3 - 9720*U^2*V + 1035180*U^2 + 58320*U*V^2 - 408240*U*V - 4330260*U - 18144*V^3 - 128304*V^2 + 1732104*V + 2125764) *
      (2 * polySix V - 5 * polySix U) := by
    unfold polySix; ring
  rw [hF, mul_zero] at hid
  linarith

theorem weierstrass_map_r10 (U V : ℤ) (h : polySix V = 10 * polySix U) :
    let D := U - V
    let Px := 563*U^2 - 46*U*V - 5400*U - 31*V^2 + 540*V + 4374
    let Py := 15930*U^3 - 1350*U^2*V - 288360*U^2 - 1350*U*V^2 + 22680*U*V + 1443420*U - 108*V^3 + 16362*V^2 - 144342*V - 1062882
    Py ^ 2 = Px ^ 3 + D ^ 2 * Px ^ 2 - 1633 * D ^ 4 * Px + 97763 * D ^ 6 := by
  dsimp only
  have hF : polySix V - 10 * polySix U = 0 := by linarith
  have hid :
      (15930*U^3 - 1350*U^2*V - 288360*U^2 - 1350*U*V^2 + 22680*U*V + 1443420*U - 108*V^3 + 16362*V^2 - 144342*V - 1062882)^2 -
      ((563*U^2 - 46*U*V - 5400*U - 31*V^2 + 540*V + 4374)^3 +
       (U - V)^2 * (563*U^2 - 46*U*V - 5400*U - 31*V^2 + 540*V + 4374)^2 -
       1633 * (U - V)^4 * (563*U^2 - 46*U*V - 5400*U - 31*V^2 + 540*V + 4374) +
       97763 * (U - V)^6) =
      (-7581600*U^3 + 174960*U^2*V + 140142960*U^2 + 1137240*U*V^2 - 11022480*U*V - 701502120*U - 107892*V^3 - 7951932*V^2 + 70150212*V + 516560652) *
      (polySix V - 10 * polySix U) := by
    unfold polySix; ring
  rw [hF, mul_zero] at hid
  linarith

/-!
### Classification & Erdős 677 (`k = 6`) Bridge from the Four Certified Integer-Point Lists
-/

/-- The four finite integer-point classification statements certified by `certify_k6_complete.py`. -/
def CubicIntegralClassificationSix : Prop :=
  (∀ U V : ℤ, 49 ≤ U → U < V → polySix V = 2 * polySix U →
      (U = 105 ∧ V = 129) ∨ (U = 289 ∧ V = 361) ∨ (U = 1089 ∧ V = 1369)) ∧
  (∀ U V : ℤ, 49 ≤ U → U < V → polySix V = 5 * polySix U → U = 64 ∧ V = 100) ∧
  (∀ U V : ℤ, 49 ≤ U → U < V → 2 * polySix V = 5 * polySix U → U = 169 ∧ V = 225) ∧
  (∀ U V : ℤ, 49 ≤ U → U < V → polySix V = 10 * polySix U → U = 137 ∧ V = 281)

/-- Exact classification of ALL length-6 LCM collisions `n < m`, conditional on the four
certified elliptic-curve integral-point classifications. -/
theorem erdos677_k6_classify_of_integral_lists (hclass : CubicIntegralClassificationSix)
    (n m : ℕ) (hnm : n < m) :
    Finset.lcmInterval m 6 = Finset.lcmInterval n 6 ↔
      (n = 3 ∧ m = 4) ∨ (n = 5 ∧ m = 6) ∨ (n = 13 ∧ m = 15) := by
  constructor
  · intro heq
    have hcub := lcmInterval_six_eq_implies_cubic hnm heq
    set U : ℤ := (2 * (n : ℤ) + 7) ^ 2
    set V : ℤ := (2 * (m : ℤ) + 7) ^ 2
    have hU49 : 49 ≤ U := by
      have : (7 : ℤ) ≤ 2 * (n : ℤ) + 7 := by omega
      nlinarith
    have hUV : U < V := by
      have h1 : (0 : ℤ) < 2 * (n : ℤ) + 7 := by omega
      have h2 : 2 * (n : ℤ) + 7 < 2 * (m : ℤ) + 7 := by omega
      nlinarith
    rcases hclass with ⟨h2, h5, h52, h10⟩
    rcases hcub with hc | hc | hc | hc
    · rcases h2 U V hU49 hUV hc with ⟨hU, hV⟩ | ⟨hU, hV⟩ | ⟨hU, hV⟩
      · exfalso
        have hpos : (0 : ℤ) < 2 * (n : ℤ) + 7 := by omega
        have h10 : 2 * (n : ℤ) + 7 ≤ 10 ∨ 11 ≤ 2 * (n : ℤ) + 7 := by omega
        rcases h10 with hle | hge <;> nlinarith
      · right; left
        have hposN : (0 : ℤ) < 2 * (n : ℤ) + 7 := by omega
        have hposM : (0 : ℤ) < 2 * (m : ℤ) + 7 := by omega
        have hn17 : 2 * (n : ℤ) + 7 = 17 := by nlinarith
        have hm19 : 2 * (m : ℤ) + 7 = 19 := by nlinarith
        omega
      · right; right
        have hposN : (0 : ℤ) < 2 * (n : ℤ) + 7 := by omega
        have hposM : (0 : ℤ) < 2 * (m : ℤ) + 7 := by omega
        have hn33 : 2 * (n : ℤ) + 7 = 33 := by nlinarith
        have hm37 : 2 * (m : ℤ) + 7 = 37 := by nlinarith
        omega
    · rcases h5 U V hU49 hUV hc with ⟨hU, _⟩
      exfalso
      have hposN : (0 : ℤ) < 2 * (n : ℤ) + 7 := by omega
      have hn8 : 2 * (n : ℤ) + 7 = 8 := by nlinarith
      omega
    · rcases h52 U V hU49 hUV hc with ⟨hU, hV⟩
      left
      have hposN : (0 : ℤ) < 2 * (n : ℤ) + 7 := by omega
      have hposM : (0 : ℤ) < 2 * (m : ℤ) + 7 := by omega
      have hn13 : 2 * (n : ℤ) + 7 = 13 := by nlinarith
      have hm15 : 2 * (m : ℤ) + 7 = 15 := by nlinarith
      omega
    · rcases h10 U V hU49 hUV hc with ⟨hU, _⟩
      exfalso
      have hposN : (0 : ℤ) < 2 * (n : ℤ) + 7 := by omega
      have h11 : 2 * (n : ℤ) + 7 ≤ 11 ∨ 12 ≤ 2 * (n : ℤ) + 7 := by omega
      rcases h11 with hle | hge <;> nlinarith
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Erdős Problem 677 for `k = 6`, conditional on `CubicIntegralClassificationSix`. -/
theorem erdos677_k6_of_integral_lists (hclass : CubicIntegralClassificationSix) :
    ∀ m n : ℕ, m ≥ n + 6 → Finset.lcmInterval m 6 ≠ Finset.lcmInterval n 6 := by
  intro m n hmn heq
  have hcls := (erdos677_k6_classify_of_integral_lists hclass n m (by omega)).mp heq
  omega

#print axioms lcmInterval_six_exact
#print axioms lcmInterval_six_eq_implies_cubic
#print axioms weierstrass_map_r2
#print axioms weierstrass_map_r5
#print axioms weierstrass_map_r5_2
#print axioms weierstrass_map_r10
#print axioms erdos677_k6_classify_of_integral_lists
#print axioms erdos677_k6_of_integral_lists

end Erdos677Research
