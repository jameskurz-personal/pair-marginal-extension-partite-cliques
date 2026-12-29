module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import Pair.Triangle
public import Pair.Joint

@[expose] public section
noncomputable section
namespace PairExtension

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {μ : Law X} {ν : Law Y} {ρ : Law Z} {a : ℝ}

def Link.flip (A : Link μ ν a) : Link ν μ a where
  w y x := A.w x y
  pos y x := A.pos x y
  cap y x := A.cap x y
  row := A.col
  col := A.row

theorem onePair (A : Link μ ν a) (B : Link ν ρ a) (D : Link μ ρ a)
    (ha : 0 < a) (hs : 7*a ≤ 1) {c : ℝ} (hc : Scalar.Fits a c) :
    ∃ K : ∀ x, Link (A.next x) (D.next x) c,
      ∀ y z, μ.E (fun x => (A.next x).mass y * (D.next x).mass z * (K x).w y z) =
        ν.mass y * ρ.mass z * B.w y z := by
  obtain ⟨K,e⟩ := Link.triangle A B D.flip ha hs hc
  refine ⟨K, fun y z => ?_⟩
  rw [← e, ← Law.mul]
  apply μ.cong; intro x
  change ν.mass y * A.w x y * (ρ.mass z * D.w x z) * (K x).w y z =
    ν.mass y * ρ.mass z * (A.w x y * D.w x z * (K x).w y z)
  ring

/-- Orient each unordered pair once. Both orders then use the same triangle. -/
theorem orient {n : ℕ} {T : Fin n → Type} [∀ i, Fintype (T i)]
    {m : ∀ i, Law (T i)} (W : Density T) {c : ℝ}
    (K : ∀ i j : Fin n, i < j → Link (m i) (m j) c)
    (up : ∀ i j (e : i < j), W i j = (K i j e).w)
    (dn : ∀ i j (e : i < j) (x : T i) (y : T j), W j i y x = (K i j e).w x y) :
    Compatible m W c := by
  constructor
  · intro i j h x y
    rcases lt_or_gt_of_ne h with e|e
    · rw [up i j e,dn i j e]
    · rw [up j i e,dn j i e]
  · intro i j h x y
    rcases lt_or_gt_of_ne h with e|e
    · rw [up i j e]; exact (K i j e).pos x y
    · rw [dn j i e]; exact (K j i e).pos y x
  · intro i j h x y
    rcases lt_or_gt_of_ne h with e|e
    · rw [up i j e]; exact (K i j e).cap x y
    · rw [dn j i e]; exact (K j i e).cap y x
  · intro i j h x
    rcases lt_or_gt_of_ne h with e|e
    · rw [up i j e]; exact (K i j e).row x
    · exact ((m j).cong fun y => dn j i e y x).trans ((K j i e).col x)

variable {n : ℕ} {X : Fin (n+1) → Type} [∀ i, Fintype (X i)]
    {μ : ∀ i, Law (X i)} {W : Density X} {a c : ℝ}

abbrev Rest (X : Fin (n+1) → Type) (i : Fin n) := X i.succ

/-- The conditional atom mass is the original mass times the density with part zero.
Its definition is independent of the partner chosen for a triangle. -/
def Compatible.tilt (h : Compatible μ W a) (x : X 0) (i : Fin n) : Law (Rest X i) :=
  (h.link 0 i.succ (Fin.succ_ne_zero i).symm).next x

def Step (a c : ℝ) := 0 < a ∧ 7*a ≤ 1 ∧ Scalar.Fits a c

theorem condition (h : Compatible μ W a) (step : 2 ≤ n → Step a c) :
    ∃ V : X 0 → Density (Rest X), (∀ x, Compatible (h.tilt x) (V x) c) ∧
      ∀ i j : Fin n, i < j → ∀ y z, (μ 0).E (fun x =>
        (h.tilt x i).mass y * (h.tilt x j).mass z * V x i j y z) =
        (μ i.succ).mass y * (μ j.succ).mass z * W i.succ j.succ y z := by
  have aux (i j : Fin n) (e : i < j) :
      ∃ K : ∀ x, Link (h.tilt x i) (h.tilt x j) c, ∀ y z, (μ 0).E (fun x =>
        (h.tilt x i).mass y * (h.tilt x j).mass z * (K x).w y z) =
        (μ i.succ).mass y * (μ j.succ).mass z * W i.succ j.succ y z := by
    obtain ⟨ha,hs,hc⟩ := step (by omega)
    exact onePair (h.link 0 i.succ (Fin.succ_ne_zero i).symm)
      (h.link i.succ j.succ (fun eq => e.ne (Fin.succ_inj.mp eq))) (h.link 0 j.succ (Fin.succ_ne_zero j).symm) ha hs hc
  choose K hk using aux
  let V : X 0 → Density (Rest X) := fun x i j y z =>
    if e : i < j then (K i j e x).w y z else if e : j < i then (K j i e x).w z y else 0
  refine ⟨V,fun x => orient (m := h.tilt x) (V x) (fun i j e => K i j e x) ?_ ?_,?_⟩
  · intro i j e; funext y z; simp [V,e]
  · intro i j e y z; simp [V,e,not_lt.mpr e.le]
  · intro i j e y z; simpa only [V,dite_eq_left e] using hk i j e y z

end PairExtension
