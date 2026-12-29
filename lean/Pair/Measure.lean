module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import Pair.Thresholds
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section
noncomputable section
namespace PairExtension

open MeasureTheory

def Law.pmf {T : Type} [Fintype T] (P : Law T) : PMF T :=
  PMF.ofFintype (fun x => ENNReal.ofReal (P.mass x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => P.pos i), P.total, ENNReal.ofReal_one])

variable {r : ℕ} {X : Fin r → Type} [∀ i, Fintype (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
  {μ : ∀ i, Law (X i)} {W : Density X}

def JointMeasure (μ : ∀ i, Law (X i)) (W : Density X) : Prop :=
  ∃ P : Measure (Tuple X), IsProbabilityMeasure P ∧
    ∀ i j, i ≠ j → ∀ x y,
      P {t | t i = x ∧ t j = y} =
        ENNReal.ofReal ((μ i).mass x * (μ j).mass y * W i j x y)

theorem Realizes.measure {P : Law (Tuple X)} (h : Realizes μ W P) : JointMeasure μ W := by
  classical
  refine ⟨P.pmf.toMeasure, inferInstance, ?_⟩
  intro i j e x y
  rw [PMF.toMeasure_apply_fintype, ← h.fiber i j e x y,
    ENNReal.ofReal_sum_of_nonneg (fun t _ => by split; exact P.pos t; exact le_rfl)]
  apply Finset.sum_congr rfl
  intro t _
  by_cases k : t i = x ∧ t j = y
  · rw [Set.indicator_of_mem (show t ∈ {t : Tuple X | t i = x ∧ t j = y} from k),
      ite_eq_left k]
    rfl
  · rw [Set.indicator_of_notMem (show t ∉ {t : Tuple X | t i = x ∧ t j = y} from k)]
    simp [k]

theorem measureLinear (hr : 3 ≤ r) (h : Compatible μ W (1/linearB r)) : JointMeasure μ W :=
  (pairExtensionLinear hr h).elim fun _ d => d.measure

theorem measureHarmonic (hr : 3 ≤ r) (h : Compatible μ W (1/harmonicB r)) : JointMeasure μ W :=
  (pairExtensionHarmonic hr h).elim fun _ d => d.measure

end PairExtension
