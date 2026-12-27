import Proofs.Combinatorics.GNRSEarRoutes

/-!
# Absorbing a matching into the starting blocks

Orient each chord towards its higher endpoint. Give the component
of its lower endpoint, after deleting the higher endpoint from the
private route, to the lower endpoint. That component has an actual
edge to the higher endpoint. This works directly with connected
reserves, without having to choose paths in them.
-/

namespace GNRS.Ear
open SimpleGraph Disc Set Bend

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {S : Set V}
  {g : Fin n → V} {M : Family n} {U : Chord n → Set V} {i j : Fin n}

/-- A route contributes at most one component, to its smaller
endpoint. Isolated endpoints are represented by singletons. -/
def fringe (G : SimpleGraph V) (g : Fin n → V) (M : Family n) (U : Chord n → Set V)
    (i : Fin n) := {z | z = g i ∨ ∃ j, i < j ∧ ({i,j} : Chord n) ∈ M ∧
      z ∈ part G (U {i,j} \ {g j}) (g i)}

theorem pin (i : Fin n) : g i ∈ fringe G g M U i := .inl rfl

theorem fringe_conn (i : Fin n) : (G.induce (fringe G g M U i)).Connected := by
  apply Via.gather (pin i)
  rintro z (rfl | ⟨j,lt,h,m⟩)
  · exact Via.refl _ (pin i)
  have init := Via.start m
  exact Via.along (part_connected G init) (fun _ e => .inr ⟨j,lt,h,e⟩) (mem_part G init) m

namespace Routes
variable (routes : Routes G S g M U) (inj : Function.Injective g)
include routes

theorem in_fringe {z} (h : z ∈ fringe G g M U i) : z = g i ∨ z ∈ S := by
  rcases h with e | ⟨j,_,p,m⟩
  · exact .inl e
  exact .inr ((routes.route _ p).sub (part_sub G _ _ m).1)

include inj

theorem fringe_pin (h : g j ∈ fringe G g M U i) : j = i := by
  rcases h with e | ⟨k,_,p,m⟩
  · exact inj e
  obtain ⟨m,off⟩ := part_sub G _ _ m
  have := ((routes.route _ p).ends j).mp m
  simp only [Finset.mem_insert,Finset.mem_singleton] at this
  exact this.resolve_right (fun e => off (congrArg g e))

theorem fringe_dis (ne : i ≠ j) : Disjoint (fringe G g M U i) (fringe G g M U j) := by
  apply Set.disjoint_left.mpr
  intro z hi hj
  rcases hi with eq | ⟨k,lt,p,m⟩
  · subst z
    exact ne (routes.fringe_pin inj hj)
  rcases hj with eq | ⟨l,gt,q,v⟩
  · subst z
    exact ne (routes.fringe_pin inj (.inr ⟨k,lt,p,m⟩)).symm
  have diff : ({i,k} : Chord n) ≠ {j,l} := by
    intro eq
    have h : i ∈ ({j,l} : Chord n) := eq ▸ (by simp : i ∈ ({i,k} : Chord n))
    have g : j ∈ ({i,k} : Chord n) := eq.symm ▸ (by simp : j ∈ ({j,l} : Chord n))
    simp only [Finset.mem_insert,Finset.mem_singleton] at h g
    omega
  exact Set.disjoint_left.mp (routes.disjoint _ p _ q diff)
    (part_sub G _ _ m).1 (part_sub G _ _ v).1

private theorem forward (lt : i < j) (mem : ({i,j} : Chord n) ∈ M) :
    Touch G (fringe G g M U i) (fringe G g M U j) := by
  have h := routes.route _ mem
  have start : g i ∈ U {i,j} \ {g j} :=
    ⟨(h.ends i).mpr (by simp),inj.ne lt.ne⟩
  have stop : g j ∈ U {i,j} := (h.ends j).mpr (by simp)
  obtain ⟨u,hu,v,⟨_,e⟩,edge⟩ := part_exit h.conn start ⟨_,stop,rfl⟩
  change v = g j at e
  subst v
  exact ⟨u,.inr ⟨j,lt,mem,hu⟩,_,pin j,edge⟩

theorem fringe_edge (matching : Matching M) (mem : ({i,j} : Chord n) ∈ M) :
    Touch G (fringe G g M U i) (fringe G g M U j) := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact routes.forward inj lt mem
  · subst j
    have size := matching.two _ mem
    simp at size
  rw [Finset.pair_comm] at mem
  exact (routes.forward inj gt mem).symm

#print axioms fringe_conn
#print axioms fringe_pin
#print axioms fringe_dis
#print axioms fringe_edge

end Routes
end GNRS.Ear
