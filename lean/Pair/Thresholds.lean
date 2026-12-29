module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import Pair.Extension

@[expose] public section
noncomputable section
namespace PairExtension

def linearB (r : ℕ) : ℝ := 9*r/2-5

def correction (r : ℕ) : ℝ := ∑ j ∈ Finset.Ico 3 r, 1/(j : ℝ)

def harmonicB (r : ℕ) : ℝ := 4*r-5+2*correction r

theorem linearLower {r : ℕ} (hr : 3 ≤ r) : 7 ≤ linearB r := by
  unfold linearB
  linarith [(show (3:ℝ) ≤ r by exact_mod_cast hr)]

theorem harmonicLower {r : ℕ} (hr : 3 ≤ r) : 7 ≤ harmonicB r := by
  have h : 0 ≤ correction r := Finset.sum_nonneg fun j _ => by positivity
  unfold harmonicB
  linarith [(show (3:ℝ) ≤ r by exact_mod_cast hr)]

theorem advance {u v : ℝ} (hu : 7 ≤ u) (hv : 0 < v)
    (e : v + (4+7/u) ≤ u ∨ (13 ≤ u ∧ v + 9/2 ≤ u)) : Step (1/u) (1/v) := by
  have p : 0 < u := by linarith
  have t : 0 < 1/u := by positivity
  have q : 7*(1/u) ≤ 1 := by rw [← mul_div_assoc,div_le_iff₀ p]; linarith
  refine ⟨t,q,Scalar.step t q hv ?_⟩
  have eq : 1/u*u = 1 := one_div_mul_cancel p.ne'
  rcases e with h|⟨h,j⟩
  · left
    rw [← mul_div_assoc, mul_one]
    linarith only [mul_le_mul_of_nonneg_left h t.le,eq]
  · right
    constructor
    · rw [← mul_div_assoc, div_le_iff₀ p]; linarith
    · linarith only [mul_le_mul_of_nonneg_left j t.le,eq]

/-- The auxiliary excess 1 for fewer than three parts suffices for the first triangle. -/
def schedule (B : ℕ → ℝ) (r : ℕ) : ℝ := if 3 ≤ r then 1/B r else 1

theorem baseStep {B : ℕ → ℝ} (hb : 7 ≤ B 3) :
    Step (schedule B (2+1)) (schedule B 2) := by
  have p : 0 < B 3 := by linarith
  have l : 7/B 3 ≤ 1 := (div_le_iff₀ p).mpr (by linarith)
  simpa [schedule] using advance hb zero_lt_one (.inl (by linarith))

theorem linearStep (n : ℕ) (hn : 2 ≤ n) :
    Step (schedule linearB (n+1)) (schedule linearB n) := by
  by_cases h : 3 ≤ n
  · simp only [schedule, ite_eq_left h, ite_eq_left (show 3 ≤ n+1 by omega)]
    apply advance (linearLower (by omega)) (by linarith [linearLower h])
    right
    have : (3:ℝ) ≤ n := by exact_mod_cast h
    unfold linearB
    push_cast
    constructor <;> linarith
  · obtain rfl : n = 2 := by omega
    exact baseStep (linearLower le_rfl)

theorem harmonicStep (n : ℕ) (hn : 2 ≤ n) :
    Step (schedule harmonicB (n+1)) (schedule harmonicB n) := by
  by_cases h : 3 ≤ n
  · simp only [schedule, ite_eq_left h, ite_eq_left (show 3 ≤ n+1 by omega)]
    apply advance (harmonicLower (by omega)) (by linarith [harmonicLower h])
    left
    have t : (3:ℝ) ≤ n := by exact_mod_cast h
    have p : 0 < harmonicB (n+1) := by linarith [harmonicLower (show 3 ≤ n+1 by omega)]
    have q : 0 ≤ correction (n+1) := Finset.sum_nonneg fun j _ => by positivity
    have e : 7/harmonicB (n+1) ≤ 2/(n:ℝ) := by
      rw [div_le_div_iff₀ p (by linarith : (0:ℝ) < n)]
      unfold harmonicB; push_cast; linarith
    have eq : correction (n+1) = correction n + 1/(n:ℝ) := Finset.sum_Ico_succ_top h _
    unfold harmonicB at *
    push_cast at *
    rw [eq] at *
    linarith [show (2:ℝ)/n = 2*(1/n) by ring]
  · obtain rfl : n = 2 := by omega
    exact baseStep (harmonicLower le_rfl)

variable {r : ℕ} {X : Fin r → Type} [∀ i, Fintype (X i)]
    {μ : ∀ i, Law (X i)} {W : Density X}

theorem pairExtensionLinear (hr : 3 ≤ r) (h : Compatible μ W (1/linearB r)) :
    ∃ P, Realizes μ W P :=
  extension _ linearStep (by simpa [schedule,hr] using h)

theorem pairExtensionHarmonic (hr : 3 ≤ r) (h : Compatible μ W (1/harmonicB r)) :
    ∃ P, Realizes μ W P :=
  extension _ harmonicStep (by simpa [schedule,hr] using h)

theorem Realizes.fiber {P : Law (Tuple X)} (d : Realizes μ W P)
    (i j : Fin r) (e : i ≠ j) (x : X i) (y : X j)
    [DecidableEq (X i)] [DecidableEq (X j)] :
    (∑ t : Tuple X, if t i = x ∧ t j = y then P.mass t else 0) =
      (μ i).mass x * (μ j).mass y * W i j x y := by
  rw [← d.pair i j e]
  unfold Law.E
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : t i = x <;> by_cases k : t j = y <;> simp [hit,h,k]

end PairExtension
