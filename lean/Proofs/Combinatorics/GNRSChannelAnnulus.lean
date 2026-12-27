import Proofs.Combinatorics.GNRSChannelAnnulusBase
import Proofs.Combinatorics.GNRSChannelAnnulusAttach

/-!
# A channel and private matching routes give an annulus

Only edges of the retained portion of the channel need be available
in the target graph. All chord interiors are absorbed at row zero.
The resulting model includes every original retained block and is
contained in the union of the channel band and the society.
-/

namespace GNRS.Flat.Channel
open SimpleGraph Disc Set Bend

variable {V : Type*} {G H : SimpleGraph V} {n d a p r s : ℕ} {i j : Fin n}
  {S : Set V} {M : Family n} {U : Chord n → Set V} (C : Channel H n d)

/-- Branch sets of the requested annulus, including the extra
component of any chord oriented out of a first-row vertex. -/
def branches (G : SimpleGraph V) (a : ℕ) (M : Family n) (U : Chord n → Set V)
    (i : Fin n) (r : ℕ) :=
  C.base a i r ∪ {z | r = 0 ∧ z ∈ Ear.fringe G (C.stop (a-1)) M U i}

theorem branches_sub (routes : Ear.Routes G S (C.stop (a-1)) M U)
    (ha : 1 ≤ a) (hd : a+2*p ≤ d) (hr : r ≤ 2*p) :
    C.branches G a M U i r ⊆ C.band a (2*p) ∪ S := by
  rintro z (h | ⟨rfl,h⟩)
  · exact .inl (C.reach hr h)
  rcases routes.in_fringe h with rfl | hz
  · exact .inl (C.reach hr (C.root ha (by omega) i))
  exact .inr hz

theorem branches_conn
    (ha : 1 ≤ a) (hd : a+2*p ≤ d)
    (edges : ∀ x ∈ C.band a (2*p), ∀ y ∈ C.band a (2*p), H.Adj x y → G.Adj x y)
    (hr : r ≤ 2*p) :
    (G.induce (C.branches G a M U i r)).Connected := by
  have base : (G.induce (C.base a i r)).Connected :=
    (C.base_conn (a := a) (r := r) (by omega) i).mono
      (fun u v e => edges _ (C.reach hr u.property) _ (C.reach hr v.property) e)
  by_cases eq : r = 0
  · subst r
    have whole : C.branches G a M U i 0 =
        C.base a i 0 ∪ Ear.fringe G (C.stop (a-1)) M U i := by
      ext
      simp [branches]
    rw [whole]
    exact induce_union_connected base.preconnected (Ear.fringe_conn i).preconnected
      ⟨_,C.root ha (by omega) i,Ear.pin i⟩
  have same : C.branches G a M U i r = C.base a i r := by ext; simp [branches,eq]
  rw [same]
  exact base

/-- Only a root of the corresponding block can belong to a fringe
and a base cell simultaneously. -/
private theorem foreign (routes : Ear.Routes G S (C.stop (a-1)) M U)
    (ha : 1 ≤ a) (hd : a+2*p ≤ d)
    (off : C.band a (2*p) ∩ S ⊆ range (C.stop (a-1))) (hr : r ≤ 2*p)
    (ne : i ≠ j ∨ r ≠ 0) :
    Disjoint (C.base a i r) (Ear.fringe G (C.stop (a-1)) M U j) := by
  apply Set.disjoint_left.mpr
  intro z hz h
  have eq : z = C.stop (a-1) j := by
    rcases routes.in_fringe h with e | e
    · exact e
    obtain ⟨k,rfl⟩ := off ⟨C.reach hr hz,e⟩
    exact congrArg _ (routes.fringe_pin (C.inj ha (by omega)) h)
  subst z
  exact Set.disjoint_left.mp (C.base_dis (a := a) (by omega) (by omega) ne)
    hz (C.root ha (by omega) j)

theorem branches_dis (routes : Ear.Routes G S (C.stop (a-1)) M U)
    (ha : 1 ≤ a) (hd : a+2*p ≤ d)
    (off : C.band a (2*p) ∩ S ⊆ range (C.stop (a-1)))
    (hr : r ≤ 2*p) (hs : s ≤ 2*p) (ne : i ≠ j ∨ r ≠ s) :
    Disjoint (C.branches G a M U i r) (C.branches G a M U j s) := by
  apply Set.disjoint_left.mpr
  rintro z (left | ⟨rfl,left⟩) (right | ⟨rfl,right⟩)
  · exact Set.disjoint_left.mp (C.base_dis (a := a) (by omega) (by omega) ne) left right
  · exact Set.disjoint_left.mp (C.foreign routes ha hd off hr ne) left right
  · exact Set.disjoint_left.mp (C.foreign routes ha hd off hs (by omega)) right left
  exact Set.disjoint_left.mp (routes.fringe_dis (C.inj ha (by omega)) (by omega)) left right

/-- A prescribed model with the displayed branch sets. The channel
can be in a different graph provided its selected internal edges are
available in the target. -/
theorem realize (ha : 1 ≤ a) (hd : a+2*p ≤ d) (matching : Matching M)
    (routes : Ear.Routes G S (C.stop (a-1)) M U)
    (off : C.band a (2*p) ∩ S ⊆ range (C.stop (a-1)))
    (edges : ∀ x ∈ C.band a (2*p), ∀ y ∈ C.band a (2*p), H.Adj x y → G.Adj x y) :
    ∃ A : Annulus G M p, A.cell = C.branches G a M U := by
  have move {r s} {i j} (hr : r ≤ 2*p) (hs : s ≤ 2*p)
      (e : Touch H (C.base a i r) (C.base a j s)) :
      Touch G (C.branches G a M U i r) (C.branches G a M U j s) := by
    obtain ⟨x,hx,y,hy,xy⟩ := e
    exact ⟨x,.inl hx,y,.inl hy,edges _ (C.reach hr hx) _ (C.reach hs hy) xy⟩
  refine ⟨⟨C.branches G a M U,fun _ _ hr => C.branches_conn ha hd edges hr,
    fun _ _ _ _ hr hs ne => C.branches_dis routes ha hd off hr hs ne,?_,?_,?_⟩,rfl⟩
  · intro o i j r hr step
    exact move hr hr (C.base_across _ _ (clock_step step))
  · intro i r hr
    exact move hr.le hr (C.base_down (by omega) _)
  intro i j mem
  exact (routes.fringe_edge (C.inj ha (by omega)) matching mem).mono
    (fun _ h => .inr ⟨rfl,h⟩) (fun _ h => .inr ⟨rfl,h⟩)

/-- Common-host formulation. -/
theorem annulus (ha : 1 ≤ a) (hd : a+2*p ≤ d) (matching : Matching M)
    (routes : Ear.Routes H S (C.stop (a-1)) M U)
    (off : C.band a (2*p) ∩ S ⊆ range (C.stop (a-1))) :
    Nonempty (Annulus H M p) := by
  obtain ⟨A,_⟩ := C.realize ha hd matching routes off (fun _ _ _ _ e => e)
  exact ⟨A⟩

#print axioms branches_sub
#print axioms branches_conn
#print axioms branches_dis
#print axioms realize
#print axioms annulus

end GNRS.Flat.Channel
