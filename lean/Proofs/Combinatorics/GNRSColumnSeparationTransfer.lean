import Proofs.Combinatorics.GNRSColumnSeparationBarrier

/-!
# Changing the source of the broad-band component

The stored metric cap and the source used for layers are auxiliary.
A descending witness already has a path of length at most r/50.
Choosing another cap above r therefore preserves its length exactly,
even when the other endpoint is in a disconnected component.
-/

noncomputable section
namespace GNRS.Column.Root.Contour
open SimpleGraph Links.Schedule

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r : ℝ} {x y : V}
  {I J : Set ℝ} {S T : D.Region I}

namespace Region

/-- Use the very same endpoint and path, changing the band cap only. -/
theorem Descends.transfer {f : R.Index × ℝ → ℝ} {w : S.Point}
    (p : Descends r (f ∘ point) w) (hr : 0 < r) (room : r < T.B) :
    Descends r (f ∘ point) (⟨w.col,w.ht,w.mem⟩ : T.Point) := by
  obtain ⟨z,lo,hi,drop,path⟩ := p
  let w' : T.Point := ⟨w.col,w.ht,w.mem⟩
  let z' : T.Point := ⟨z.col,z.ht,z.mem⟩
  have eq : dist w' z' = dist w z :=
    le_antisymm (path.bounds T.B)
      (Links.le_capped (by linarith only [hi,hr,room])
        (fun _ q => Links.Travel.bounds q S.B))
  change Descends _ _ w'
  refine ⟨z',?_⟩
  rw [eq]
  exact ⟨lo,hi,drop,path⟩

end Region

/-- Both descents transfer, without any connectivity hypothesis between
the endpoints, sources, or the chosen layer components. -/
theorem Survives.transfer [Fintype V] {A : D.Valid (1/10^70) r false (F 0)}
    (p : D.Survives F r J S x y A) (room : r < T.B) : D.Survives F r J T x y A :=
  ⟨p.pair,p.nested,p.first,p.second,p.down.transfer p.pair.pos room,
    p.partner.transfer p.pair.pos room⟩

#print axioms Region.Descends.transfer
#print axioms Survives.transfer
end GNRS.Column.Root.Contour
