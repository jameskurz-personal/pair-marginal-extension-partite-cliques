module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import Pair.Decomposition
public import Pair.Obstruction
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section
noncomputable section
namespace PairExtension

namespace Partite

/-- Uniform guarantee over every finite part size. -/
def Guarantees (r : ℕ) (δ : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] (G : SimpleGraph (Fin r × α)) (d : Fin r → α → ℕ),
    PartiteGraph G → Balanced G d →
    (∀ i x, (1-δ)*(Fintype.card α : ℝ) ≤ (d i x : ℝ)) → HasDecomposition G

/-- Supremum of missing-degree fractions for which every locally balanced graph works. -/
def deficit (r : ℕ) := sSup {δ : ℝ | Guarantees r δ}

theorem deficitBounds {r : ℕ} (hr : 3 ≤ r) :
    1/(9*(r:ℝ)-8) ≤ deficit r ∧ deficit r ≤ 1/((r:ℝ)-1) := by
  have low : Guarantees r (1/(9*(r:ℝ)-8)) := by
    intro α _ G d g b u
    exact decompositionLinear hr g b u
  have upper : ∀ δ ∈ {δ : ℝ | Guarantees r δ}, δ ≤ 1/((r:ℝ)-1) := by
    intro δ h
    by_contra! l
    apply noDecomposition hr (show 1 ≤ 1 from le_rfl)
    apply h (Colored r 1) (obstruction r 1) _ coloredPartite coloredBalance
    intro i x
    have j : ∃ j : Fin r, i ≠ j := by
      by_cases e : i.val = 0
      · exact ⟨⟨1,by omega⟩,by intro eq; have := congrArg Fin.val eq; simp [e] at this⟩
      · exact ⟨⟨0,by omega⟩,fun eq => e (congrArg Fin.val eq)⟩
    obtain ⟨j,e⟩ := j
    have eq : degree (obstruction r 1) i x j = (r-1-1)*1 := coloredBalance i x j e
    rw [← eq, coloredDegree hr i x j e]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left l.le _) (by positivity)
  exact ⟨le_csSup (s := {δ : ℝ | Guarantees r δ}) ⟨_,upper⟩ low,
    csSup_le ⟨_,low⟩ upper⟩

theorem optimalOrder : Asymptotics.IsTheta Filter.atTop deficit (fun r => 1/(r:ℝ)) := by
  have bounds (r : ℕ) (hr : 3 ≤ r) :
      ‖deficit r‖ ≤ 2 * ‖1/(r:ℝ)‖ ∧ ‖1/(r:ℝ)‖ ≤ 9 * ‖deficit r‖ := by
    obtain ⟨l,u⟩ := deficitBounds hr
    have t : (3:ℝ) ≤ r := by exact_mod_cast hr
    have p : (0:ℝ) < r := by linarith
    have q : 0 < 9*(r:ℝ)-8 := by linarith
    have j : 0 < (r:ℝ)-1 := by linarith
    have hd : 0 ≤ deficit r := (by positivity : 0 ≤ 1/(9*(r:ℝ)-8)).trans l
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hd,abs_of_pos (by positivity : 0 < 1/(r:ℝ))]
    constructor
    · refine u.trans ?_
      rw [← mul_div_assoc, div_le_div_iff₀ j p]; linarith
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 9))
      rw [← mul_div_assoc, div_le_div_iff₀ p q]; linarith
  exact ⟨Asymptotics.IsBigO.of_bound 2 (Filter.eventually_atTop.mpr ⟨3,fun r hr => (bounds r hr).1⟩),
    Asymptotics.IsBigO.of_bound 9 (Filter.eventually_atTop.mpr ⟨3,fun r hr => (bounds r hr).2⟩)⟩

end Partite
end PairExtension
