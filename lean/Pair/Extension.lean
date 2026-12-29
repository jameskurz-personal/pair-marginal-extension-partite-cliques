module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import Pair.Condition

@[expose] public section
noncomputable section
namespace PairExtension

variable {r : ℕ} {T : Fin r → Type} [∀ i, Fintype (T i)]
    {m : ∀ i, Law (T i)} {U : Density T}

theorem realizeOrdered {a : ℝ} (h : Compatible m U a) (P : Law (Tuple T))
    (single : ∀ i x, P.E (fun t => hit (t i) x) = (m i).mass x)
    (pair : ∀ i j, i < j → ∀ x y, P.E (fun t => hit (t i) x * hit (t j) y) =
      (m i).mass x * (m j).mass y * U i j x y) : Realizes m U P := by
  refine ⟨single, fun i j e x y => ?_⟩
  rcases lt_or_gt_of_ne e with l|l
  · exact pair i j l x y
  · rw [h.symm i j e, mul_comm ((m i).mass x), ← pair j i l]
    exact P.cong fun t => mul_comm _ _

variable {n : ℕ} {X : Fin (n+1) → Type} [∀ i, Fintype (X i)]
    {μ : ∀ i, Law (X i)} {W : Density X} {a c : ℝ}

/-- Mix the conditional product-space laws. Pairs containing coordinate zero use
the singleton identities. Every other pair uses the corresponding triangle. -/
theorem extendOne (h : Compatible μ W a) (step : 2 ≤ n → Step a c)
    (ih : ∀ (m : ∀ i, Law (Rest X i)) (V : Density (Rest X)),
      Compatible m V c → ∃ P, Realizes m V P) :
    ∃ P, Realizes μ W P := by
  obtain ⟨V,hV,avg⟩ := condition h step
  choose Q hQ using fun x => ih (h.tilt x) (V x) (hV x)
  refine ⟨(μ 0).mix Q (fun x t => Fin.cons (α := X) x t), realizeOrdered h _ ?_ ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero =>
      intro y
      rw [Law.evalMix]
      simp only [Fin.cons_zero, Law.const]
      unfold Law.E
      rw [Finset.sum_eq_single y]
      · simp [hit]
      · intro x _ hx; simp [hit,hx]
      · simp
    | succ j =>
      intro y
      rw [Law.evalMix]
      simp only [Fin.cons_succ, fun x => (hQ x).single j y]
      have e := (h.link 0 j.succ (Fin.succ_ne_zero j).symm).col y
      change (μ 0).E (fun x => (μ j.succ).mass y * W 0 j.succ x y) = _
      rw [Law.mul, show (μ 0).E (fun x => W 0 j.succ x y) = 1 from e, mul_one]
  · intro i j
    induction j using Fin.cases with
    | zero => intro e; exact (Fin.not_lt_zero i e).elim
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        intro _ y z
        rw [Law.evalMix]
        simp only [Fin.cons_zero,Fin.cons_succ,Law.mul,fun x => (hQ x).single j z]
        change (μ 0).E (fun x => hit x y * ((μ j.succ).mass z * W 0 j.succ x z)) = _
        unfold Law.E
        rw [Finset.sum_eq_single y]
        · simp [hit,mul_assoc]
        · intro x _ hx; simp [hit,hx]
        · simp
      | succ i =>
        intro e y z
        have l := Fin.succ_lt_succ_iff.mp e
        rw [Law.evalMix]
        refine Eq.trans ((μ 0).cong ?_) (avg i j l y z)
        intro x
        simp only [Fin.cons_succ]
        exact (hQ x).pair i j l.ne y z

/-- Induction from the empty tuple. The first two steps need no triangle estimate. -/
theorem extension (b : ℕ → ℝ) (step : ∀ n, 2 ≤ n → Step (b (n+1)) (b n))
    (h : Compatible m U (b r)) : ∃ P, Realizes m U P := by
  induction r with
  | zero =>
    refine ⟨Law.point (fun i => Fin.elim0 i), fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    exact extendOne h (step n) fun m' V hV => ih hV

end PairExtension
