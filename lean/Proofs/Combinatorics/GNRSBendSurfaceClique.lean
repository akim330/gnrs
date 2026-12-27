import Proofs.Combinatorics.GNRSBendSurfaceContacts
import Proofs.Combinatorics.GNRSBendSurfaceRoll

/-!
# A clique minor from successive thick handles and crosscaps

Use the final marked column of each successive pattern as a
frontier. The first pattern supplies a starting point. Each
later pattern can perform both required kinds of prefix moves,
so the contact construction applies unchanged to mixed sequences.
The annulus need only have enough rows for the desired branches.
-/
noncomputable section
open scoped Classical
namespace GNRS.Bend
open SimpleGraph Grid.Route

universe u
variable {V : Type u} {G : SimpleGraph V} {n p k l t q r s i j a b : ℕ}
  {M N : Family n} {o u v x y c d e z : Fin n} {σ τ : ℕ → ℕ}

open Surface

namespace Successive
variable (S : Successive M o t k)

theorem last (hk : 1 ≤ k) (i : Fin t) :
    ∃ d, Marked (S.part i) d ∧ ∀ x, Marked (S.part i) x → clock o x ≤ clock o d := by
  have row : ∃ u, Nonempty (Row (S.part i) u k) := by
    rcases S.thick i with ⟨u,A,_⟩|⟨u,A,_⟩ <;> exact ⟨u,⟨A⟩⟩
  obtain ⟨u,⟨A⟩⟩ := row
  let D := Finset.univ.filter (Marked (S.part i))
  have mem (x) : x ∈ D ↔ Marked (S.part i) x := by simp [D]
  have ne : D.Nonempty := ⟨A.x ⟨0,hk⟩,(mem _).mpr ⟨_,A.chord ⟨0,hk⟩,by simp⟩⟩
  obtain ⟨d,hd,max⟩ := D.exists_max_image (clock o) ne
  exact ⟨d,(mem _).mp hd,fun x hx => max x ((mem _).mpr hx)⟩

include S in
theorem schedule (hp : 0 < p) (wide : 2*p ≤ k) : Nonempty (Schedule M o t p) := by
  choose D hD max using S.last (by omega)
  refine ⟨⟨D,?_⟩⟩
  intro i hi
  let a : Fin t := ⟨i,by omega⟩
  let b : Fin t := ⟨i+1,hi⟩
  have pos : Within (S.part b) o (D a) (D b) := fun z hz =>
    ⟨S.before a b (Nat.lt_succ_self _) _ _ (hD a) hz,max _ _ hz⟩
  rcases S.thick b with h|h
  · exact crosscap_moves h (S.sub b) pos wide
  exact handle_moves h (S.sub b) pos wide

end Successive

/-- For a clique of order p, thickness 2p and 2p²+1 successive
patterns suffice. The extra factor of two in thickness permits
the cut of each pattern to be chosen independently. -/
theorem Annulus.surface_clique (A : Annulus G M q) (S : Successive M o t k)
    (depth : p ≤ 2*q) (room : 2*(p*p)+1 ≤ t) (thick : 2*p ≤ k) :
    Problem.Minor (completeGraph (Fin p)) G := by
  rcases p with _|p
  · exact ⟨fun _ => ∅,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  obtain ⟨L⟩ := S.schedule (Nat.succ_pos p) thick
  exact L.clique A depth room

#print axioms Successive.last
#print axioms Successive.schedule
#print axioms Annulus.surface_clique

end GNRS.Bend
