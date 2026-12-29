module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import Pair.Graph

@[expose] public section
noncomputable section
namespace PairExtension

namespace Partite
open scoped Classical
variable {r : ℕ} {α : Type} [Fintype α] (G : SimpleGraph (Fin r × α))

variable {G} {d : Fin r → α → ℕ} {m B : ℝ}

namespace Scale
variable (s : Scale G d m B)

def law (i : Fin r) : Law α where
  mass x := (d i x : ℝ)/m
  pos x := div_nonneg (s.pos i x).le s.mp.le
  total := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv,show ∑ x, (d i x : ℝ) = m from s.sum i,div_self s.mp.ne']

def density (G : SimpleGraph (Fin r × α)) (d : Fin r → α → ℕ) (m : ℝ) :
    Density (fun _ : Fin r => α) := fun i j x y =>
  edge G i j x y * m / ((d i x : ℝ)*d j y)

theorem normalized (i j : Fin r) (x y : α) :
    (s.law j).mass y * density G d m i j x y = edge G i j x y / d i x := by
  have p := s.pos i x
  have q := s.pos j y
  have h := s.mp
  unfold law density
  dsimp
  field_simp

theorem compatible (hb : 7 ≤ B) :
    Compatible (X := fun _ : Fin r => α) s.law (density G d m) (1/B) := by
  constructor
  · intro i j _ x y
    unfold density edge
    rw [G.adj_comm, mul_comm ((d i x : ℝ)) ((d j y : ℝ))]
  · intro i j _ x y
    have p := s.mp
    unfold density edge
    split <;> positivity
  · intro i j _ x y
    have b : 0 < B := by linarith
    unfold density edge
    split
    · rw [one_mul]; exact s.bound i j x y
    · rw [zero_mul,zero_div]; positivity
  · intro i j e x
    unfold Law.E
    simp only [s.normalized]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv, degreeSum, s.bal i x j e, div_self (s.pos i x).ne']

/-- Multiplication by the common edge count gives exactly the adjacency indicator. -/
theorem weighted {P : Law (Fin r → α)}
    (h : Realizes (X := fun _ : Fin r => α) s.law (density G d m) P)
    (i j : Fin r) (e : i ≠ j) (x y : α) :
    (∑ t : Fin r → α, if t i = x ∧ t j = y then m * P.mass t else 0) =
      edge G i j x y := by
  rw [show (∑ t : Fin r → α, if t i = x ∧ t j = y then m * P.mass t else 0) =
      m * (∑ t : Fin r → α, if t i = x ∧ t j = y then P.mass t else 0) by
      simp only [Finset.mul_sum,mul_ite,mul_zero]]
  rw [h.fiber i j e x y, mul_assoc ((s.law i).mass x), s.normalized]
  have p := s.pos i x
  have k := s.mp
  change m * ((d i x : ℝ)/m * _) = _
  field_simp

theorem decompose (hg : PartiteGraph G) {P : Law (Fin r → α)}
    (h : Realizes (X := fun _ : Fin r => α) s.law (density G d m) P) :
    HasDecomposition G := by
  have p (t : Fin r → α) := mul_nonneg s.mp.le (P.pos t)
  refine ⟨fun t => m * P.mass t,p,?_,?_⟩
  · intro t ht
    unfold IsTransversal at ht
    push Not at ht
    obtain ⟨i,j,e,non⟩ := ht
    have eq := s.weighted h i j e (t i) (t j)
    have z : edge G i j (t i) (t j) = 0 := by simp [edge,non]
    rw [z] at eq
    apply le_antisymm _ (p t)
    have u := Finset.single_le_sum (s := Finset.univ)
      (f := fun v : Fin r → α => if v i = t i ∧ v j = t j then m * P.mass v else 0)
      (fun v _ => by split; exact p v; exact le_rfl) (Finset.mem_univ t)
    simpa only [eq, and_self, ite_true] using u
  · intro i j x y adj
    have e : i ≠ j := by rintro rfl; exact hg i x y adj
    rw [s.weighted h i j e]
    simp [edge,adj]

end Scale

/-- Transfer either extension theorem to graphs, handling the empty part size separately. -/
theorem reduction (hr : 3 ≤ r) (hg : PartiteGraph G) (h : Balanced G d)
    (hb : 7 ≤ B) (u : Dense d (2*B+2))
    (ext : ∀ (μ : Fin r → Law α) (W : Density (fun _ : Fin r => α)),
      Compatible (X := fun _ : Fin r => α) μ W (1/B) → ∃ P, Realizes μ W P) :
    HasDecomposition G := by
  cases isEmpty_or_nonempty α with
  | inl empty =>
    exact ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, fun _ _ x => isEmptyElim x⟩
  | inr inhabited =>
    obtain ⟨m,s⟩ := scale hr hb h u
    obtain ⟨P,hP⟩ := ext _ _ (s.compatible hb)
    exact s.decompose hg hP

theorem decompositionLinear (hr : 3 ≤ r) (hg : PartiteGraph G) (h : Balanced G d)
    (u : Dense d (9*r-8)) : HasDecomposition G := by
  refine reduction hr hg h (linearLower hr) ?_ (fun _ _ => pairExtensionLinear hr)
  rwa [show 2*linearB r+2 = 9*(r:ℝ)-8 by unfold linearB; ring]

theorem decompositionHarmonic (hr : 3 ≤ r) (hg : PartiteGraph G) (h : Balanced G d)
    (u : Dense d (8*r-8+4*correction r)) : HasDecomposition G := by
  refine reduction hr hg h (harmonicLower hr) ?_ (fun _ _ => pairExtensionHarmonic hr)
  rwa [show 2*harmonicB r+2 = 8*(r:ℝ)-8+4*correction r by unfold harmonicB; ring]

end Partite
end PairExtension
