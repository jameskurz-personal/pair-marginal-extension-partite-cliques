module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import Pair.Thresholds
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section
noncomputable section
namespace PairExtension

namespace Partite
open scoped Classical
variable {r : ℕ} {α : Type} [Fintype α] (G : SimpleGraph (Fin r × α))

def degree (i : Fin r) (x : α) (j : Fin r) : ℕ :=
  (Finset.univ.filter fun y => G.Adj (i,x) (j,y)).card

def edge (i j : Fin r) (x y : α) : ℝ := if G.Adj (i,x) (j,y) then 1 else 0

theorem degreeSum (i j : Fin r) (x : α) :
    ∑ y, edge G i j x y = degree G i x j := by
  unfold edge degree
  rw [Finset.sum_boole]

def IsTransversal (t : Fin r → α) : Prop :=
  ∀ i j, i ≠ j → G.Adj (i,t i) (j,t j)

/-- Tuple indices choose one vertex from every part. -/
def HasDecomposition : Prop :=
  ∃ w : (Fin r → α) → ℝ, (∀ t, 0 ≤ w t) ∧
    (∀ t, ¬ IsTransversal G t → w t = 0) ∧
    ∀ i j x y, G.Adj (i,x) (j,y) →
      (∑ t : Fin r → α, if t i = x ∧ t j = y then w t else 0) = 1

def PartiteGraph : Prop := ∀ i x y, ¬ G.Adj (i,x) (i,y)

variable (d : Fin r → α → ℕ)

def Balanced : Prop := ∀ i x j, i ≠ j → degree G i x j = d i x

def Dense (D : ℝ) : Prop :=
  ∀ i x, (1-1/D)*(Fintype.card α : ℝ) ≤ (d i x : ℝ)

def total (i : Fin r) : ℝ := ∑ x, (d i x : ℝ)

variable {G d}

theorem commonTotal (h : Balanced G d) (i j : Fin r) : total d i = total d j := by
  by_cases e : i = j
  · rw [e]
  have eq (u v : Fin r) (l : u ≠ v) :
      total d u = ∑ x, ∑ y, edge G u v x y := by
    unfold total
    simp only [degreeSum,h u _ v l]
  rw [eq i j e,eq j i (Ne.symm e),Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _
  unfold edge
  rw [G.adj_comm]

theorem totalUpper (h : Balanced G d) {i j : Fin r} (e : i ≠ j) :
    total d i ≤ (Fintype.card α : ℝ)^2 := by
  have u (x : α) : (d i x : ℝ) ≤ Fintype.card α := by
    rw [← h i x j e]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  calc
    _ ≤ ∑ _x : α, (Fintype.card α : ℝ) := Finset.sum_le_sum fun x _ => u x
    _ = _ := by simp [sq]

theorem ratio {B n m x y : ℝ} (hb : 7 ≤ B) (hn : 0 < n) (hm : m ≤ n^2)
    (hx : (1-1/(2*B+2))*n ≤ x) (hy : (1-1/(2*B+2))*n ≤ y) :
    m/(x*y) ≤ 1+1/B := by
  have b : 0 < B := by linarith
  have p : 0 < (1-1/(2*B+2))*n :=
    mul_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))) hn
  rw [div_le_iff₀ (mul_pos (p.trans_le hx) (p.trans_le hy))]
  refine hm.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul hx hy p.le (p.le.trans hx)) (by positivity)))
  have q : 1 ≤ (1+1/B)*(1-1/(2*B+2))^2 := by
    field_simp
    nlinarith
  linarith only [mul_le_mul_of_nonneg_right q (sq_nonneg n)]

structure Scale (G : SimpleGraph (Fin r × α)) (d : Fin r → α → ℕ) (m B : ℝ) : Prop where
  bal : Balanced G d
  pos : ∀ i x, 0 < (d i x : ℝ)
  mp : 0 < m
  sum : ∀ i, total d i = m
  bound : ∀ i j x y, m / ((d i x : ℝ)*d j y) ≤ 1 + 1/B

theorem scale [Nonempty α] (hr : 3 ≤ r) {B : ℝ} (hb : 7 ≤ B)
    (h : Balanced G d) (u : Dense d (2*B+2)) : ∃ m, Scale G d m B := by
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,by omega⟩
  have e : i ≠ j := by simp [i,j]
  have n : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have p (k : Fin r) (x : α) : 0 < (d k x : ℝ) := by
    refine lt_of_lt_of_le (mul_pos (sub_pos.mpr ?_) n) (u k x)
    rw [div_lt_one (by linarith : 0 < 2*B+2)]; linarith
  exact ⟨total d i,h,p,Finset.sum_pos (fun x _ => p i x) Finset.univ_nonempty,
    fun k => commonTotal h k i, fun k l x y => ratio hb n (totalUpper h e) (u k x) (u l y)⟩

end Partite
end PairExtension
