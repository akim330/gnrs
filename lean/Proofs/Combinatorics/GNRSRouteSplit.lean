import Proofs.Combinatorics.GNRSRouteJoin

/-!
# Splitting a chord along its middle

When two spare contacts occur on the same middle, their order
along the path specifies two disjoint retained segments. Even if
the contacts are adjacent, each new middle omits the other segment.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route
open SimpleGraph Disc Bend Set

variable {V : Type*} {n : ℕ} {G H : SimpleGraph V} {f : Fin n → V}
  {M : Family n} {U : Boxes V n} {p q : Chord n}
  {I L R A B C D F : Set V} {a b u v : Fin n} {x y z t : V}

namespace Tap

/-- The attachments on the other side of a cut cannot meet the
retained core. Both old and new legs have unique contacts. -/
lemma clear_other (w : Packing G H f M U)
    (l : Leg H f (U p) F a x A) (g : Tap H f M U p u z L)
    (d : D ⊆ (U p).core) (sep : Disjoint C D) (xc : x ∈ C) (zc : z ∈ C) :
    Disjoint A D ∧ Disjoint L D := by
  constructor
  · apply Set.disjoint_left.mpr
    intro i ha hd
    have e := l.unique _ ha (d hd)
    exact Set.disjoint_left.mp sep xc (e ▸ hd)
  apply Set.disjoint_left.mpr
  intro i hl hd
  have e := g.only p g.member _ hl ((w.holds _ g.member).inside (d hd))
  exact Set.disjoint_left.mp sep zc (e ▸ hd)

lemma apart (w : Packing G H f M U)
    (l : Leg H f (U p) (L ∪ R) a x A) (r : Leg H f (U p) (L ∪ R) b y B)
    (g : Tap H f M U p u z L) (h : Tap H f M U p v t R)
    (ab : Disjoint A B) (lr : Disjoint L R)
    (c : C ⊆ (U p).core) (d : D ⊆ (U p).core) (sep : Disjoint C D)
    (xc : x ∈ C) (zc : z ∈ C) (yd : y ∈ D) (td : t ∈ D) :
    Disjoint (join A C L).body (join B D R).body := by
  obtain ⟨ad,ld⟩ := g.clear_other w l d sep xc zc
  obtain ⟨bc,rc⟩ := h.clear_other w r c sep.symm yd td
  have ar := l.clear.mono_right Set.subset_union_right
  have bl := r.clear.mono_right Set.subset_union_left
  simp only [join,Set.disjoint_union_left,Set.disjoint_union_right]
  exact ⟨⟨⟨⟨sep,ad⟩,ld⟩,⟨⟨bc.symm,ab⟩,bl.symm⟩⟩,⟨⟨rc.symm,ar⟩,lr⟩⟩

lemma must_split (w : Tight G H f M U) (big : 4 ≤ M.card) (s : Band G H I f)
    (g : Tap H f M U p u z L) (h : Tap H f M U q v t R)
    (avoid : Avoids H f M U (L ∪ R)) (uv : u ≠ v)
    (ha : a ∈ p) (hb : b ∈ p) (ne : a ≠ b) :
    p = q ∧ Crooked (insert {a,u} (insert {b,v} (M.erase p))) := by
  rcases w.crooked.reroute g.member h.member g.unused h.unused uv ha hb ne with
    ⟨e,i,j⟩ | ⟨e,i,j⟩ | k
  · exact (g.fails w big s avoid Set.subset_union_left i j).elim
  · exact (h.fails w big s avoid Set.subset_union_right i j).elim
  exact k

open List

lemma no_split (w : Tight G H f M U) (big : 4 ≤ M.card) (s : Band G H I f)
    (g : Tap H f M U p u z L) (h : Tap H f M U p v t R)
    (avoid : Avoids H f M U (L ∪ R)) (lr : Disjoint L R) (uv : u ≠ v)
    (ha : a ∈ p) (hb : b ∈ p) (ne : a ≠ b)
    (l : Leg H f (U p) (L ∪ R) a x A) (r : Leg H f (U p) (L ∪ R) b y B)
    (ab : Disjoint A B) {P : List V} (line : Line G x y P) (eq : nodes P = (U p).core)
    (ord : [z,t] <+ P) : False := by
  have hp := g.member
  have good := (g.must_split w big s h avoid uv ha hb ne).2
  obtain ⟨C,D,J,left,right,sep,_⟩ := Ear.double_cut line ord
  have c : C ⊆ (U p).core := eq ▸ left.sub
  have d : D ⊆ (U p).core := eq ▸ right.sub
  have one : C ⊂ (U p).core :=
    ⟨c,fun e => Set.disjoint_left.mp sep (e h.place) right.contact⟩
  have two : D ⊂ (U p).core :=
    ⟨d,fun e => Set.disjoint_left.mp sep left.contact (e g.place)⟩
  have split := g.apart w.toPacking l r h ab lr c d sep left.start left.contact
    right.start right.contact
  have first := (w.erase hp).add hp (h.carry r right.conn right.start right.contact)
    two (h.away w.toPacking r d)
  have dis (i) (hi : i ∈ insert {b,v} (M.erase p)) :
      Disjoint (join A C L).body (Function.update U {b,v} (join B D R) i).body := by
    by_cases e : i = {b,v}
    · rwa [e,Function.update_self]
    rw [Function.update_of_ne e]
    exact g.away w.toPacking l c i ((Finset.mem_insert.mp hi).resolve_left e)
  have second := first.add hp (g.carry l left.conn left.start left.contact) one dis
  exact w.obstruction hp big second good (.inr (fork_card hp hb g.unused h.unused uv a))

/-- Two simultaneous entries are impossible. The order of their
contacts determines which old endpoint goes with which new one. -/
theorem no_two (w : Tight G H f M U) (big : 4 ≤ M.card) (s : Band G H I f)
    (g : Tap H f M U p u z L) (h : Tap H f M U q v t R)
    (lr : Disjoint L R) (avoid : Avoids H f M U (L ∪ R)) : False := by
  have uv : u ≠ v := by
    rintro rfl
    exact Set.disjoint_left.mp lr g.start h.start
  have zt : z ≠ t := by
    rintro rfl
    exact Set.disjoint_left.mp lr g.hit h.hit
  obtain ⟨a,b,ne,eq⟩ := Finset.card_eq_two.mp (w.crooked.two _ g.member)
  have ha : a ∈ p := by simp [eq]
  have hb : b ∈ p := by simp [eq]
  have e := (g.must_split w big s h avoid uv ha hb ne).1
  subst q
  obtain ⟨x,y,A,B,P,l,r,d,c,k⟩ := w.spine big s avoid g.member ha hb ne
  have pz : z ∈ nodes P := k.symm ▸ g.place
  have pt : t ∈ nodes P := k.symm ▸ h.place
  rcases pair_or pz pt zt with o|o
  · exact g.no_split w big s h avoid lr uv ha hb ne l r d c k o
  exact g.no_split w big s h avoid lr uv hb ha ne.symm r l d.symm c.reverse
    (nodes_reverse.trans k) (by simpa using o.reverse)

#print axioms clear_other
#print axioms apart
#print axioms must_split
#print axioms no_split
#print axioms no_two

end Tap

/-- The entire union of the middles, including all contacts with
H, can be separated from the rim in H at cost at most twice the
number of chords plus one. -/
theorem Tight.separator (w : Tight G H f M U) (big : 4 ≤ M.card) (s : Band G H I f) :
    ∃ X Y, Grid.Separation H X Y ∧ Set.range f ⊆ X ∧ targets M U ⊆ Y ∧
      (X ∩ Y).ncard ≤ 2*M.card+1 := by
  by_contra no
  have strong : Strong H (Set.range f) (targets M U) (2*M.card+2) := by
    intro X Y h left right
    exact Nat.lt_of_not_ge fun small => no ⟨X,Y,h,left,right,small⟩
  obtain ⟨N,W,h,k,p,q,u,v,z,t,L,R,a,b,d,e⟩ := w.expose s (by omega) strong
  exact a.no_two h (by omega) s b d e

#print axioms Tight.separator
end GNRS.Route
