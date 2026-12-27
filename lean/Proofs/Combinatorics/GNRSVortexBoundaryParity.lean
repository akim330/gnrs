module

public import Proofs.Combinatorics.GNRSVortexDual
public import Proofs.Combinatorics.GNRSFlagParity

/-!
# Parity at one end of a separating edge

If an edge separates two distinct classes of faces, the component
of the first face meets another separating edge at the same vertex.
Apply boundary parity before attaching any edges, so that components
are the vertices and the colors are the current face classes.
-/

@[expose] public section

noncomputable section
namespace GNRS.Vortex.FlagMap

variable {W I : Type*} {G : SimpleGraph W} [Finite I] (D : FlagMap G I)
  {S : Set (Sym2 W)}

/-- Two distinct incident edges are necessary at each vertex on
the boundary of a union of faces. -/
theorem second {i : I} (hi : ¬D.dual S i (D.b i)) :
    ∃ j, D.tail j = D.tail i ∧ D.tail (D.a j) ≠ D.tail (D.a i) ∧
      ¬D.dual S j (D.b j) := by
  have hc (j : I) : D.face S (D.c j) = D.face S j := (D.face_eq.mpr (D.dual_c j)).symm
  have ne : D.face S (D.b i) ≠ D.face S i := fun e => hi (D.face_eq.mp e.symm)
  have hm (x : I) : D.mate ∅ x = D.b x := D.mate_out (Set.notMem_empty _)
  obtain ⟨j, hji, hp, he, hn⟩ := D.second_exit (R := ∅) hc i (by rwa [hm])
  rw [hm] at hn
  have ht := D.place_empty.mp hp
  refine ⟨j, ht, ?_, fun h => hn ((D.face_eq.mpr h).symm.trans he)⟩
  intro eq
  exact (D.pair i j ht.symm eq.symm).elim hji (fun e => ne (e ▸ he))

end GNRS.Vortex.FlagMap
