module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import Pair.Graph

@[expose] public section
noncomputable section
namespace PairExtension

namespace Partite
open scoped Classical

abbrev Colored (r k : ℕ) := Fin (r-1) × Fin k

def obstruction (r k : ℕ) : SimpleGraph (Fin r × Colored r k) where
  Adj u v := u.1 ≠ v.1 ∧ u.2.1 ≠ v.2.1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {r k : ℕ}

theorem coloredPartite : PartiteGraph (obstruction r k) :=
  fun _ _ _ h => h.1 rfl

theorem coloredBalance :
    Balanced (obstruction r k) (fun _ _ => (r-1-1)*k) := by
  intro i x j e
  have eq : ∑ y, edge (obstruction r k) i j x y = (((r-1-1)*k : ℕ) : ℝ) := by
    rw [Fintype.sum_prod_type]
    have u (b : Fin (r-1)) :
        (∑ z : Fin k, edge (obstruction r k) i j x (b,z)) =
          (if x.1 ≠ b then (1:ℝ) else 0)*k := by
      by_cases h : x.1 ≠ b <;> simp [edge,obstruction,e,h]
    simp only [u,← Finset.sum_mul,Finset.sum_boole,Finset.filter_ne,
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,Nat.cast_mul]
  rw [degreeSum] at eq
  exact_mod_cast eq

theorem coloredDegree (hr : 3 ≤ r) (i : Fin r) (x : Colored r k) (j : Fin r) (e : i ≠ j) :
    (degree (obstruction r k) i x j : ℝ) =
      (1-1/((r:ℝ)-1))*(Fintype.card (Colored r k) : ℝ) := by
  have t : (3:ℝ) ≤ r := by exact_mod_cast hr
  have p : 0 < (r:ℝ)-1 := by linarith
  rw [coloredBalance i x j e, Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ r-1),Nat.cast_sub (by omega : 1 ≤ r),
    Nat.cast_one]
  field_simp

theorem noTransversal (hr : 3 ≤ r) (t : Fin r → Colored r k) :
    ¬ IsTransversal (obstruction r k) t := by
  intro h
  have u : Function.Injective (fun i => (t i).1) := by
    intro i j e
    by_contra l
    exact (h i j l).2 e
  have q := Fintype.card_le_of_injective _ u
  simp only [Fintype.card_fin] at q
  omega

theorem noDecomposition (hr : 3 ≤ r) (hk : 1 ≤ k) :
    ¬ HasDecomposition (obstruction r k) := by
  rintro ⟨w,_,z,h⟩
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,by omega⟩
  let x : Colored r k := (⟨0,by omega⟩, ⟨0,by omega⟩)
  let y : Colored r k := (⟨1,by omega⟩, ⟨0,by omega⟩)
  have e : (obstruction r k).Adj (i,x) (j,y) := by simp [obstruction,i,j,x,y]
  have zero (t) := z t (noTransversal hr t)
  have bad := h i j x y e
  simp [zero] at bad

end Partite
end PairExtension
