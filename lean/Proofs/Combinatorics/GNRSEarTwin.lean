import Proofs.Combinatorics.GNRSEarPanel

/-!
# Trimming a cross and using it as an end panel

From a cross in the local society, obtain two private threads whose
only contacts with the entire original rim are their endpoints.
Orient both paths from the second half of the four positions to
the first half, making the first bank cut at the third position.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V : Type*} {G : SimpleGraph V} {S D Z R X : Set V}
  {L I : List V} {x y t : V}

/-- A cross in D, ordered as on I and trimmed relative to L. -/
structure Twin (G : SimpleGraph V) (S : Set V) (L I : List V) (D : Set V) where
  a : V
  b : V
  c : V
  d : V
  P : Set V
  Q : Set V
  order : [a,b,c,d] <+ I
  first : Thread G S (nodes L) a c P
  second : Thread G S (nodes L) b d Q
  left : P ⊆ D
  right : Q ⊆ D
  apart : Disjoint P Q

lemma Thread.localize (h : Thread G D R x y X) (sub : D ⊆ S)
    (rim : R ⊆ nodes L) (same : D ∩ nodes L ⊆ R) :
    Thread G S (nodes L) x y X :=
  ⟨h.sub.trans sub,h.conn,h.left,h.right,rim h.first,rim h.last,h.ne,
    fun _ u r => h.ends _ u (same ⟨h.sub u,r⟩)⟩

theorem twin (nd : I.Nodup) (sub : D ⊆ S) (rim : nodes I ⊆ nodes L)
    (same : D ∩ nodes L ⊆ nodes I) (bad : ¬ Clear G D I) :
    Nonempty (Twin G S L I D) := by
  unfold Clear at bad
  push Not at bad
  obtain ⟨a,b,c,d,ord,cross⟩ := bad
  obtain ⟨x,y,z,t,P,Q,o,p⟩ := cross.trim ord nd
  have n := nd.sublist o
  have xz : x ≠ z := fun e => (List.nodup_cons.mp n).1 (by simp [e])
  have yt : y ≠ t := fun e => (List.nodup_cons.mp n.of_cons).1 (by simp [e])
  obtain ⟨U,u,h⟩ := thread_of_link p.left p.first p.third (o.subset (by simp))
    (o.subset (by simp)) xz p.ac
  obtain ⟨W,w,k⟩ := thread_of_link p.right p.second p.fourth (o.subset (by simp))
    (o.subset (by simp)) yt p.bd
  exact ⟨x,y,z,t,U,W,o,h.localize sub rim same,k.localize sub rim same,h.sub,k.sub,
    p.apart.mono u w⟩

namespace Twin

variable (p : Twin G S L I D)

/-- The total reserve of the two paths. -/
def tracks := p.P ∪ p.Q

lemma sub : p.tracks ⊆ D := union_subset p.left p.right

lemma point : p.c ∈ p.tracks := .inl p.first.right

lemma position : p.c ∈ I := p.order.subset (by simp)

lemma rim : p.c ∈ L := p.first.last

/-- A cut at c and a second cut beyond the four points split both
members of the cross. The two members witness one another. -/
def panel (sub : p.tracks ⊆ Z) (ord : Subcycle [p.a,p.b,p.c,p.d,t] L) :
    Panel G S L p.c t Z p.tracks Bool where
  a i := if i then p.d else p.c
  b i := if i then p.b else p.a
  U i := if i then p.Q else p.P
  cover := by ext; simp [tracks]
  path := by
    rintro (_|_)
    · exact p.first.symm
    exact p.second.symm
  apart := by
    rintro (_|_) (_|_) ne
    · exact (ne rfl).elim
    · exact p.apart
    · exact p.apart.symm
    exact (ne rfl).elim
  left := by
    rintro (_|_)
    · exact .inl rfl
    exact .inr (ord.shorter (by simp))
  right := by
    rintro (_|_)
    · have q : Subcycle [p.a,p.c,t] L := ord.shorter (by simp)
      exact .inr (q.shift (List.isRotated_append (l := [p.a,p.c]) (l' := [t])))
    have q : Subcycle [p.b,p.c,t] L := ord.shorter (by simp)
    exact .inr (q.shift (List.isRotated_append (l := [p.b,p.c]) (l' := [t])))
  inside := by
    have q : Subcycle [p.a,p.b,p.c,p.d] L := ord.shorter (by simp)
    rintro (_|_)
    · exact ⟨p.d,sub (.inr p.second.right),q.turn.turn.front⟩
    exact ⟨p.a,sub (.inl p.first.left),q.turn.turn.turn.front⟩
  outside := by
    have q : Subcycle [p.a,p.b,p.c,p.d] L := ord.shorter (by simp)
    rintro (_|_)
    · exact ⟨p.b,sub (.inr p.second.left),q.front⟩
    exact ⟨p.c,sub (.inl p.first.right),q.turn.front⟩

end Twin

#print axioms Twin
#print axioms Thread.localize
#print axioms twin
#print axioms Twin.tracks
#print axioms Twin.sub
#print axioms Twin.point
#print axioms Twin.position
#print axioms Twin.rim
#print axioms Twin.panel
end GNRS.Ear
