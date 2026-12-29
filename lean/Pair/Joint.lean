module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import Pair.Base

@[expose] public section
noncomputable section
namespace PairExtension

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {μ : Law X} {ν : Law Y} {ρ : Law Z} {a : ℝ}

open scoped Classical

def hit {T : Type} (x y : T) : ℝ := if x = y then 1 else 0

namespace Law
def mix (μ : Law X) (Q : X → Law Y) (f : X → Y → Z) : Law Z where
  mass z := μ.E fun x => (Q x).E fun y => hit (f x y) z
  pos z := μ.lower fun x => (Q x).lower fun y => by unfold hit; split <;> norm_num
  total := by
    unfold E
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have inner (x : X) : ∑ z, ∑ y, (Q x).mass y * hit (f x y) z = 1 := by
      rw [Finset.sum_comm]
      simp [hit,(Q x).total]
    simp only [inner, mul_one, μ.total]

theorem evalMix (Q : X → Law Y) (f : X → Y → Z) (g : Z → ℝ) :
    (μ.mix Q f).E g = μ.E fun x => (Q x).E fun y => g (f x y) := by
  simp only [mix, E, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  simp only [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp [hit, ite_mul]

def point (x : X) : Law X where
  mass := hit x
  pos _ := by unfold hit; split <;> norm_num
  total := by simp [hit]

end Law

variable {r : ℕ} (X : Fin r → Type) [∀ j, Fintype (X j)]
abbrev Tuple := ∀ j, X j
abbrev Density := ∀ i j, X i → X j → ℝ

variable {X}
/-- Only distinct indices carry constraints. The diagonal entries may be arbitrary. -/
structure Compatible (μ : ∀ j, Law (X j)) (W : Density X) (a : ℝ) : Prop where
  symm : ∀ i j, i ≠ j → ∀ x y, W i j x y = W j i y x
  pos : ∀ i j, i ≠ j → ∀ x y, 0 ≤ W i j x y
  cap : ∀ i j, i ≠ j → ∀ x y, W i j x y ≤ 1+a
  row : ∀ i j, i ≠ j → ∀ x, (μ j).E (W i j x) = 1

/-- A joint law with prescribed singleton and pair masses on the dependent product. -/
structure Realizes (μ : ∀ j, Law (X j)) (W : Density X) (P : Law (Tuple X)) : Prop where
  single : ∀ i x, P.E (fun t => hit (t i) x) = (μ i).mass x
  pair : ∀ i j, i ≠ j → ∀ x y, P.E (fun t => hit (t i) x * hit (t j) y) =
    (μ i).mass x * (μ j).mass y * W i j x y

variable {μ : ∀ j, Law (X j)} {W : Density X}
def Compatible.link (h : Compatible μ W a) (i j : Fin r) (e : i ≠ j) :
    Link (μ i) (μ j) a where
  w := W i j
  pos := h.pos i j e
  cap := h.cap i j e
  row := h.row i j e
  col y := by
    rw [← h.row j i e.symm y]
    exact Law.cong _ fun x => h.symm i j e x y

end PairExtension
