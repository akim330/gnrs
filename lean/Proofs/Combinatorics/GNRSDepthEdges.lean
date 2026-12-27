import Proofs.Combinatorics.GNRSDepthSequence

/-!
# Every edge belongs to some interval bag

Choose the first cut whose closed left side contains both
endpoints. If one endpoint was strictly on the left before
that cut then its neighbor had to be on the closed left too.
Thus both endpoints were on the closed right, as required.
The argument includes a single repeated vertex to cover isolated
vertices without an extra hypothesis.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Grid

universe u
variable {V : Type u} {G : SimpleGraph V} {A B C D S T X Y : Set V}
  {n k t r : ℕ} {rim : Fin n → V}


namespace Sequence
variable (U : Sequence G rim k) {i j b : Fin n} {x y : V}


theorem enter (x y : V) : ∃ i : Fin n,
    x ∈ U.left (i.val+1) ∧ y ∈ U.left (i.val+1) ∧
      ¬ (x ∈ U.left i.val ∧ y ∈ U.left i.val) := by
  have endpt : x ∈ U.left n ∧ y ∈ U.left n := by rw [U.full]; simp
  have ex : ∃ t, x ∈ U.left t ∧ y ∈ U.left t := ⟨n,endpt⟩
  have early := Nat.find_min' ex endpt
  have both := Nat.find_spec ex
  have off : Nat.find ex ≠ 0 := by
    intro eq
    rw [eq, U.start] at both
    exact both.1
  let a := Nat.find ex - 1
  have eq : a+1 = Nat.find ex := by unfold a; omega
  refine ⟨⟨a, by omega⟩,?_,?_,Nat.find_min ex (by change a < _; omega)⟩
  · change x ∈ U.left (a+1)
    rw [eq]
    exact both.1
  · change y ∈ U.left (a+1)
    rw [eq]
    exact both.2

theorem common (e : x = y ∨ G.Adj x y) : ∃ i, x ∈ U.raw i ∧ y ∈ U.raw i := by
  obtain ⟨i,hx,hy,off⟩ := U.enter x y
  have sep := (U.optimal i.val).sep
  refine ⟨i,⟨hx,?_⟩,⟨hy,?_⟩⟩
  · by_contra ox
    have left := (side sep x).resolve_right ox
    exact off ⟨left,e.elim (fun eq => eq ▸ left) (neighbor sep left ox)⟩
  · by_contra oy
    have left := (side sep y).resolve_right oy
    exact off ⟨e.elim (fun eq => eq.symm ▸ left) (fun h => neighbor sep left oy h.symm),left⟩

theorem cover (x : V) : ∃ i, x ∈ U.raw i := by
  obtain ⟨i,hx,_⟩ := U.common (x := x) (.inl rfl)
  exact ⟨i,hx⟩

theorem edge (e : G.Adj x y) : ∃ i, x ∈ U.raw i ∧ y ∈ U.raw i := U.common (.inr e)

/-- Every vertex is assigned to one of its bags. This assignment
will be unique away from all adhesion sets. -/
def slot (x : V) : Fin n := Classical.choose (U.cover x)

theorem at_slot (x : V) : x ∈ U.raw (U.slot x) := Classical.choose_spec (U.cover x)

#print axioms enter
#print axioms common
#print axioms cover
#print axioms edge
#print axioms slot
#print axioms at_slot

end Sequence
end GNRS.Depth
