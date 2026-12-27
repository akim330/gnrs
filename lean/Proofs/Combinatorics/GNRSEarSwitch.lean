import Proofs.Combinatorics.GNRSEarHit
import Proofs.Combinatorics.GNRSBendReroute

/-!
# Two fresh contacts contradict edge minimality

A single successful move of a chord endpoint would let us delete an
edge on its unused tail. Failing that, the cyclic order lemma forces
two contacts onto the same chord. Splitting it between the contacts
gives an extra chord and lets us delete an edge between the buffers.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc List Set

variable {V I : Type*} {G : SimpleGraph V} {S B C : Set V} {n k : ℕ} {f : Fin n → V}
  {M : Bend.Family n} {p q : Bend.Chord n} {U : Bend.Chord n → Set V}
  {T : I → Set V} {i j : I} {x y : V} {a b w z : Fin n}

/-- A transaction chosen in a smallest graph retaining buffer
connectivity, with each of its paths trimmed to an exact reserve. -/
structure State (G : SimpleGraph V) (S : Set V) (f : Fin n → V) (k : ℕ) (T : I → Set V)
    (M : Bend.Family n) (U : Bend.Chord n → Set V) : Prop where
  critical : Critical G S f k T
  buffers : Buffers G T
  sub : ∀ i, T i ⊆ S
  apart : ∀ i j, i ≠ j → Disjoint (T i) (T j)
  crook : Bend.Crooked M
  card : M.card = k
  paths : Exact G S f M U

namespace State

lemma no_move (s : State G S f k T M U) (h : Hit G f M U (T i) p w x B)
    (ha : a ∈ p) (move : Bend.Crooked (insert {a,w} (M.erase p))) : False := by
  obtain ⟨b,hb,ne⟩ := s.crook.other h.member ha
  have pair := s.crook.pair h.member ha hb ne
  obtain ⟨P,line,eq⟩ := s.paths.line p h.member a ha b hb ne
  have px : x ∈ nodes P := eq.symm ▸ h.reserve
  obtain ⟨K,D,seg,sub,conn,dx,db⟩ := single_cut line px
  rw [eq] at seg sub
  have off := h.free b ⟨p,h.member,hb⟩
  have no : f b ∉ K := fun m =>
    off ((seg.small ⟨seg.contact,dx⟩ ⟨m,db⟩) ▸ h.point)
  have keep := s.paths.toRoutes.rest (T := T) h.member sub
  have add := h.attach (s.sub i) (s.paths.route _ h.member) pair no seg
  exact s.critical.leaves s.buffers s.apart conn dx h.point db off
    ⟨_,_,move,(Bend.hit_card h.member h.fresh a).trans s.card,
      keep.add add (h.avoid seg.sub s.paths.toRoutes)⟩

/-- Only the simultaneous two-ended replacement remains. -/
lemma must_split (s : State G S f k T M U) (h : Hit G f M U (T i) p w x B)
    (g : Hit G f M U (T j) q z y C) (wz : w ≠ z) (ha : a ∈ p) (hb : b ∈ p)
    (ab : a ≠ b) :
    p = q ∧ Bend.Crooked (insert {a,w} (insert {b,z} (M.erase p))) := by
  rcases s.crook.reroute h.member g.member h.fresh g.fresh wz ha hb ab with
    ⟨u,hu,move⟩ | ⟨v,hv,move⟩ | split
  · exact (s.no_move h hu move).elim
  · exact (s.no_move g hv move).elim
  exact split

/-- Split the path at two contacts in path order, keeping both
outer segments and discarding the middle. -/
lemma no_split (s : State G S f k T M U) (hk : 4 ≤ k) (ij : i ≠ j)
    (h : Hit G f M U (T i) p w x B) (g : Hit G f M U (T j) p z y C)
    (wz : w ≠ z) (ha : a ∈ p) (hb : b ∈ p) (ab : a ≠ b)
    {P : List V} (line : Line G (f a) (f b) P) (eq : nodes P = U p)
    (order : [x,y] <+ P) : False := by
  have split := (s.must_split h g wz ha hb ab).2
  obtain ⟨K,J,D,left,right,sep,sub,conn,dx,dy⟩ := double_cut line order
  rw [eq] at left right sub
  have path := s.paths.route _ h.member
  have cut := s.paths.toRoutes.rest (T := T) h.member sub
  have add := h.attach (s.sub i) path (s.crook.pair h.member ha hb ab)
    (Set.disjoint_right.mp sep right.start) left
  have other := g.attach (s.sub j) path (s.crook.pair h.member hb ha ab.symm)
    (Set.disjoint_left.mp sep left.start) right
  have separation := s.apart i j ij
  have old : U p ⊆ used M U := fun _ v => ⟨p,h.member,v⟩
  have disjoint : Disjoint (K ∪ B) (J ∪ C) :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr
      ⟨sep,(g.untouched.mono_right (left.sub.trans old)).symm⟩,
      Set.disjoint_union_right.mpr ⟨h.untouched.mono_right (right.sub.trans old),
        separation.mono h.sub g.sub⟩⟩
  obtain ⟨W,r⟩ := cut.two add other disjoint (h.avoid left.sub s.paths.toRoutes)
    (g.avoid right.sub s.paths.toRoutes)
  have extra : Crooked (prune G T D) S f (k+1) :=
    ⟨_,W,split,by rw [Bend.fork_card h.member hb h.fresh g.fresh wz,s.card],r⟩
  exact s.critical.leaves s.buffers s.apart conn dx h.point dy
    (Set.disjoint_right.mp separation g.point) (extra.reduce (by omega))

lemma no_two (s : State G S f k T M U) (hk : 4 ≤ k) (ij : i ≠ j)
    (h : Hit G f M U (T i) p w x B) (g : Hit G f M U (T j) q z y C) : False := by
  have wz : w ≠ z := by
    rintro rfl
    exact Set.disjoint_left.mp (s.apart i j ij) (h.sub ((h.ends w).mpr rfl))
      (g.sub ((g.ends w).mpr rfl))
  have xy : x ≠ y := by
    rintro rfl
    exact Set.disjoint_left.mp (s.apart i j ij) h.point g.point
  obtain ⟨a,b,ne,pair⟩ := Finset.card_eq_two.mp (s.crook.two _ h.member)
  have ha : a ∈ p := by simp [pair]
  have hb : b ∈ p := by simp [pair]
  have e := (s.must_split h g wz ha hb ne).1
  subst q
  obtain ⟨P,line,eq⟩ := s.paths.line p h.member a ha b hb ne
  have px : x ∈ nodes P := eq.symm ▸ h.reserve
  have py : y ∈ nodes P := eq.symm ▸ g.reserve
  rcases pair_or px py xy with order | order
  · exact s.no_split hk ij h g wz ha hb ne line eq order
  exact s.no_split hk ij h g wz hb ha ne.symm line.reverse
    (nodes_reverse.trans eq) (by simpa using order.reverse)

end State

#print axioms State
#print axioms State.no_move
#print axioms State.must_split
#print axioms State.no_split
#print axioms State.no_two
end GNRS.Ear
