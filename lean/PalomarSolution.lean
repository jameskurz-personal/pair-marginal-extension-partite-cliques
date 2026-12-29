module
/- James Kurz · Independent Researcher · james.kurz@gmail.com · ORCID 0009-0005-1784-7675 -/
public import Pair

public section
open PairExtension PairExtension.Partite

namespace PalomarPair
variable {r : ℕ} {X : Fin r → Type} [∀ i, Fintype (X i)]
    {μ : ∀ j, Law (X j)} {W : Density X}

theorem pairExtensionLinear (hr : 3 ≤ r) (h : Compatible μ W (1/linearB r)) :
    ∃ P, Realizes μ W P :=
  PairExtension.pairExtensionLinear hr h

theorem pairExtensionHarmonic (hr : 3 ≤ r) (h : Compatible μ W (1/harmonicB r)) :
    ∃ P, Realizes μ W P :=
  PairExtension.pairExtensionHarmonic hr h

variable {α : Type} [Fintype α] {G : SimpleGraph (Fin r × α)} {d : Fin r → α → ℕ}

theorem decompositionLinear (hr : 3 ≤ r) (hg : PartiteGraph G) (h : Balanced G d)
    (u : Dense d (9*r-8)) : HasDecomposition G :=
  PairExtension.Partite.decompositionLinear hr hg h u

theorem decompositionHarmonic (hr : 3 ≤ r) (hg : PartiteGraph G) (h : Balanced G d)
    (u : Dense d (8*r-8+4*correction r)) : HasDecomposition G :=
  PairExtension.Partite.decompositionHarmonic hr hg h u

theorem noDecomposition {k : ℕ} (hr : 3 ≤ r) (hk : 1 ≤ k) :
    ¬ HasDecomposition (obstruction r k) :=
  PairExtension.Partite.noDecomposition hr hk

theorem optimalOrder : Asymptotics.IsTheta Filter.atTop deficit (fun r => 1/(r:ℝ)) :=
  PairExtension.Partite.optimalOrder

end PalomarPair
