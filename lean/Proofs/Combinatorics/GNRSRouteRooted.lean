import Proofs.Combinatorics.GNRSRouteGates

/-!
# Rooting a crooked transaction at prescribed radial paths

If the exterior collar contains enough layers, any transaction of
the specified crooked order can be realized on its inner gates. The
new paths stay entirely on the inner side, apart from their two
prescribed gate vertices. They have no other gate contacts. Only
the incidence and annulus separation hypotheses are needed.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route
open SimpleGraph Disc Bend Set

variable {V : Type*} {n : ℕ} {G H : SimpleGraph V} {f : Fin n → V}
  {M : Family n} {U : Boxes V n} {p q : Chord n}
  {I L R A B C D F : Set V} {a b u v : Fin n} {x y z t : V}

variable {m d k : ℕ} {J S : Set V} {g : Fin m → V}

namespace Gates

variable [NeZero m] (D : Gates H f J g)

/-- Inside J and at most the two corresponding gates. -/
def zone (W : Box V) (p : Chord n) :=
  {x | x ∈ W.body ∧ (x ∈ J ∨ ∃ i ∈ p, g (D.index i) = x)}

lemma route {W : Box V} (h : Carries G H f p W) (s : H ≤ G) (c : W.core ⊆ J)
    (two : p.card = 2) :
    ∃ C ⊆ W.body, Ear.Route G (J ∪ Set.range g) g (p.image D.index) C := by
  have leg (i) (hi : i ∈ p) :
      ∃ z ∈ W.core, Via G (D.zone W p) (g (D.index i)) z := by
    obtain ⟨z,hz,v⟩ := h.hook i hi
    obtain ⟨_,r,used⟩ := D.cross (c hz) v
    refine ⟨z,hz,(via_sub s r).mono ?_⟩
    rintro y (e|k)
    · subst y
      exact ⟨used,.inr ⟨i,hi,rfl⟩⟩
    exact ⟨k.1,.inl k.2⟩
  obtain ⟨a,b,_,e⟩ := Finset.card_eq_two.mp two
  obtain ⟨x,hx,l⟩ := leg a (by simp [e])
  obtain ⟨y,hy,r⟩ := leg b (by simp [e])
  have inside : W.core ⊆ D.zone W p := fun _ h' => ⟨h.inside h',.inl (c h')⟩
  obtain ⟨C,t,conn,src,dst⟩ :=
    (l.trans (Via.along h.conn inside hx hy)).trans r.symm
  refine ⟨C,fun _ k => (t k).1,?_,conn,?_⟩
  · intro z hz
    rcases (t hz).2 with k|⟨i,_,eq⟩
    · exact .inl k
    exact .inr ⟨_,eq⟩
  intro i
  constructor
  · intro k
    obtain ⟨j,hj,q⟩ := (t k).2.resolve_left (D.border i)
    exact Finset.mem_image.mpr ⟨j,hj,D.distinct q⟩
  intro k
  rw [e,Finset.image_insert,Finset.image_singleton,Finset.mem_insert,Finset.mem_singleton] at k
  rcases k with rfl|rfl
  · exact src
  exact dst

lemma crop (w : Packing G H f M U) (m0 : Matching M) (s : H ≤ G)
    (inJ : targets M U ⊆ J) :
    ∃ W, Ear.Routes G (J ∪ Set.range g) g (M.image fun p => p.image D.index) W := by
  have old (q) (hq : q ∈ M.image fun p => p.image D.index) :
      ∃ p ∈ M, p.image D.index = q := Finset.mem_image.mp hq
  choose! inv mem eq using old
  choose! W sub good using fun p hp =>
    D.route (w.holds p hp) s (fun _ z => inJ ⟨p,hp,z⟩) (m0.two p hp)
  refine ⟨fun q => W (inv q),?_,?_⟩
  · intro q hq
    have r := good _ (mem _ hq)
    rw [eq _ hq] at r
    exact r
  intro p hp q hq ne
  have diff : inv p ≠ inv q := by
    intro same
    exact ne ((eq _ hp).symm.trans ((congrArg (fun t => Finset.image D.index t) same).trans
      (eq _ hq)))
  exact (w.apart _ (mem _ hp) _ (mem _ hq) diff).mono (sub _ (mem _ hp)) (sub _ (mem _ hq))

lemma renew (w : Packing G H f M U) (c : Crooked M) (pos : 0 < M.card)
    (inJ : targets M U ⊆ J) :
    Crooked (M.image fun p => p.image D.index) ∧
      (M.image fun p => p.image D.index).card = M.card := by
  have eq (a) (h : Marked M a) : D.port (D.index a) = a := by
    obtain ⟨p,hp,ha⟩ := h
    obtain ⟨x,hx,v⟩ := (w.holds _ hp).hook a ha
    exact (D.cross (inJ ⟨p,hp,hx⟩) v).1
  obtain ⟨p,hp⟩ := Finset.card_pos.mp pos
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < p.card by rw [c.two _ hp]; decide)
  apply c.reindex ⟨x,p,hp,hx⟩
  · intro a b ha hb e
    exact (eq _ ha).symm.trans ((congrArg D.port e).trans (eq _ hb))
  intro a b d ha hb hd h
  apply D.order
  rwa [eq a ha,eq b hb,eq d hd]

end Gates

/-- Rooting at prescribed gates. The original crooked transaction
may start anywhere on the outer rim, even at unused ports. -/
theorem rooted [Finite V] [NeZero m] (s : Band G H I f) (D : Gates H f J g)
    (P : Layers H (Set.range f) d) (guard : P.shield G I J)
    (big : 4 ≤ k) (size : 2*k+2 ≤ d) (h : Ear.Crooked G S f k) :
    Ear.Crooked G (J ∪ Set.range g) g k := by
  obtain ⟨M,U,w,card⟩ := tighten h H
  have inJ := w.inside (by omega) s P (by omega) guard
  obtain ⟨c,eq⟩ := D.renew w.toPacking w.crooked (by omega) inJ
  obtain ⟨W,v⟩ := D.crop w.toPacking w.crooked.toMatching s.sub inJ
  exact ⟨_,W,c,eq.trans card,v⟩


#print axioms Gates.zone
#print axioms Gates.route
#print axioms Gates.crop
#print axioms Gates.renew
#print axioms rooted

end GNRS.Route
