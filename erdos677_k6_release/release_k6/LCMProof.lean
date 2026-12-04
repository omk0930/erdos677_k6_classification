import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Order.Interval.Finset.Nat

namespace Erdos677Research

/-- The lcm of the integers `n+1, …, n+k`. -/
def windowLcm (n k : ℕ) : ℕ := (Finset.Ioc n (n + k)).lcm id

private theorem windowLcm_ne_zero (n k : ℕ) : windowLcm n k ≠ 0 := by
  apply Finset.lcm_ne_zero_iff.mpr
  intro a ha
  have ha' := (Finset.mem_Ioc.mp ha).1
  change a ≠ 0
  exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le n) ha')

private theorem valuationWitness {n k : ℕ} (positive : 0 < k) (p : ℕ) :
    ∃ a : ℕ, n < a ∧ a ≤ n + k ∧ (windowLcm n k).factorization p = a.factorization p := by
  have members : (Finset.Ioc n (n + k)).Nonempty :=
    ⟨n + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  have nonzero : ∀ a ∈ Finset.Ioc n (n + k), id a ≠ 0 := by
    intro a ha
    have ha' := (Finset.mem_Ioc.mp ha).1
    change a ≠ 0
    exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le n) ha')
  obtain ⟨a, ha, hv⟩ := (Finset.Ioc n (n + k)).exists_mem_eq_sup members (fun a => a.factorization p)
  refine ⟨a, (Finset.mem_Ioc.mp ha).1, (Finset.mem_Ioc.mp ha).2, ?_⟩
  rw [windowLcm, Finset.factorization_lcm nonzero]
  exact hv

/-- Under equality, the whole common lcm divides the lcm of the difference window. -/
theorem commonLcmDividesDifference {m n k : ℕ} (positive : 0 < k)
    (disjoint : n + k ≤ m) (same : windowLcm m k = windowLcm n k) :
    windowLcm m k ∣ windowLcm (m - n - k) (2 * k - 1) := by
  apply (Nat.factorization_le_iff_dvd (windowLcm_ne_zero _ _) (windowLcm_ne_zero _ _)).mp
  intro p
  by_cases prime : p.Prime
  · obtain ⟨a, alo, ahi, av⟩ := valuationWitness (n := n) positive p
    obtain ⟨b, blo, bhi, bv⟩ := valuationWitness (n := m) positive p
    let e := (windowLcm m k).factorization p
    have ea : e = a.factorization p := by simpa only [e, same] using av
    have eb : e = b.factorization p := bv
    have da : p ^ e ∣ a := ea ▸ Nat.ordProj_dvd a p
    have db : p ^ e ∣ b := eb ▸ Nat.ordProj_dvd b p
    have difference : b - a ∈ Finset.Ioc (m - n - k) (m - n - k + (2 * k - 1)) :=
      Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hq : p ^ e ∣ windowLcm (m - n - k) (2 * k - 1) :=
      (Nat.dvd_sub db da).trans (Finset.dvd_lcm (f := id) difference)
    have hp0 : p ^ e ≠ 0 := pow_ne_zero _ prime.ne_zero
    have valuation := (Nat.factorization_le_iff_dvd hp0 (windowLcm_ne_zero _ _)).mpr hq p
    simpa [prime.factorization_pow, e] using valuation
  · simp [Nat.factorization_eq_zero_of_not_prime _ prime]

/-- A prime in the later block is enough to separate the two lcms. -/
theorem primeInLaterWindow {m n k p : ℕ} (disjoint : n + k ≤ m)
    (prime : p.Prime) (plo : m < p) (phi : p ≤ m + k) :
    windowLcm m k ≠ windowLcm n k := by
  intro same
  have qdiv : p ∣ windowLcm m k := Finset.dvd_lcm (f := id) (Finset.mem_Ioc.mpr ⟨plo, phi⟩)
  have hq : p ∣ windowLcm n k := same ▸ qdiv
  have epos : 0 < (windowLcm n k).factorization p := by
    have fact := (Nat.factorization_le_iff_dvd prime.ne_zero (windowLcm_ne_zero _ _)).mpr hq p
    have one : 1 ≤ (windowLcm n k).factorization p := by
      simpa [prime.factorization] using fact
    omega
  have positive : 0 < k := by omega
  obtain ⟨a, alo, ahi, av⟩ := valuationWitness (n := n) positive p
  have ep : 0 < a.factorization p := av ▸ epos
  have da : p ∣ a := (dvd_pow_self p (Nat.ne_of_gt ep)).trans (Nat.ordProj_dvd a p)
  exact (Nat.not_le_of_gt (by omega : a < p)) (Nat.le_of_dvd (by omega) da)

#print axioms commonLcmDividesDifference
#print axioms primeInLaterWindow

end Erdos677Research
