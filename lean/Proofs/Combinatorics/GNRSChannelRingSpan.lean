import Proofs.Combinatorics.GNRSChannelRingBetween

/-!
# Choosing four marked corners between the two spare columns

The original interval between the two cut sites has five
consecutive pieces. Read the sector starting at the second
marked site, taking both excess ends into the upper side.
The two vertical seams and the lower side are unchanged lists
of the original wheel.
-/

namespace GNRS.Flat
open SimpleGraph Set Disc List Depth.Strip

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}
  {i g h k t j : Fin n} {p q m r z u v w : V}
  {A B C P Q I : List V}

/-- A forward interval between two spare sites, with four
internal corners marked in this order. -/
structure Span (A : List V) (z u v w : V) where
  before : List V
  left : List V
  lower : List V
  right : List V
  after : List V
  shape : A = before ++ z :: (left ++ u :: (lower ++ v :: (right ++ w :: after)))

namespace Span

variable (s : Span A z u v w)

/-- The new upper side goes to the right spare, traverses both
stems and the far wheel, and returns from the left spare. -/
def upper (p q m r : V) (P Q I : List V) :=
  s.after ++ q :: (Q ++ r :: (I ++ m :: (P ++ p :: s.before)))

theorem rotate (p q m r : V) (P Q I : List V) :
    four p A q Q r I m P ~r
      four u s.lower v s.right w (s.upper p q m r P Q I) z s.left := by
  simpa [four,s.shape,upper] using
    (List.isRotated_append (l := p :: (s.before ++ z :: s.left))
      (l' := u :: (s.lower ++ v :: (s.right ++ w ::
        (s.after ++ q :: (Q ++ r :: (I ++ m :: P)))))))

theorem upper_nodes (p q m r : V) (P Q I : List V) :
    nodes (Depth.segment w (s.upper p q m r P Q I) z) =
      (nodes (Depth.segment w s.after q) ∪ nodes (Depth.segment q Q r)) ∪
      (nodes (Depth.segment r I m) ∪ nodes (Depth.segment m P p)) ∪
      nodes (Depth.segment p s.before z) := by
  ext x
  simp only [Set.mem_union,mem_nodes,Depth.segment,upper,List.mem_cons,List.mem_append,
    List.not_mem_nil,or_false]
  tauto

variable (rot : C ~r two p A q B)
include rot

theorem head : C ~r two p s.before z
    (s.left ++ u :: (s.lower ++ v :: (s.right ++ w :: (s.after ++ q :: B)))) := by
  simpa [two,s.shape] using rot

theorem west : C ~r two z s.left u
    (s.lower ++ v :: (s.right ++ w :: (s.after ++ q :: (B ++ p :: s.before)))) := by
  refine rot.trans ?_
  simpa [two,s.shape] using (List.isRotated_append (l := p :: s.before)
    (l' := z :: (s.left ++ u :: (s.lower ++ v :: (s.right ++ w :: (s.after ++ q :: B))))))

theorem base : C ~r two u s.lower v
    (s.right ++ w :: (s.after ++ q :: (B ++ p :: (s.before ++ z :: s.left)))) := by
  refine rot.trans ?_
  simpa [two,s.shape] using (List.isRotated_append (l := p :: (s.before ++ z :: s.left))
    (l' := u :: (s.lower ++ v :: (s.right ++ w :: (s.after ++ q :: B)))))

theorem east : C ~r two v s.right w
    (s.after ++ q :: (B ++ p :: (s.before ++ z :: (s.left ++ u :: s.lower)))) := by
  refine rot.trans ?_
  simpa [two,s.shape] using
    (List.isRotated_append (l := p :: (s.before ++ z :: (s.left ++ u :: s.lower)))
      (l' := v :: (s.right ++ w :: (s.after ++ q :: B))))

theorem tail : C ~r two w s.after q
    (B ++ p :: (s.before ++ z :: (s.left ++ u :: (s.lower ++ v :: s.right)))) := by
  refine rot.trans ?_
  simpa [two,s.shape] using
    (List.isRotated_append (l := p :: (s.before ++ z :: (s.left ++ u :: (s.lower ++ v :: s.right))))
      (l' := w :: (s.after ++ q :: B)))

#print axioms rotate
#print axioms upper_nodes
#print axioms head
#print axioms west
#print axioms base
#print axioms east
#print axioms tail

end Span

namespace Wheel

variable (W : Wheel G n) (o : Fin n)

private theorem take_mark (lo : offset o i < offset o k) (hi : offset o k < offset o j)
    (hp : p ∈ W.block i) (hq : q ∈ W.block j) (m : z ∈ W.block k)
    (rot : W.rim ~r two p A q B) :
    ∃ P Q, A = P ++ z :: Q ∧ W.rim ~r two z Q q (B ++ p :: P) := by
  obtain ⟨L,R,e⟩ := List.append_of_mem (mem_nodes.mp (W.between_inner o lo hi hp hq rot m))
  refine ⟨L,R,e,rot.trans ?_⟩
  simpa [two,e] using (List.isRotated_append (l := p :: L) (l' := z :: (R ++ q :: B)))

theorem span (ig : offset o i < offset o g) (gh : offset o g < offset o h)
    (hk : offset o h < offset o k) (kt : offset o k < offset o t)
    (tj : offset o t < offset o j)
    (hp : p ∈ W.block i) (hz : z ∈ W.block g) (hu : u ∈ W.block h)
    (hv : v ∈ W.block k) (hw : w ∈ W.block t) (hq : q ∈ W.block j)
    (rot : W.rim ~r two p A q B) : Nonempty (Span A z u v w) := by
  obtain ⟨L,R,e,r⟩ := W.take_mark o ig (by omega : offset o g < offset o j) hp hq hz rot
  obtain ⟨P,Q,f,s⟩ := W.take_mark o gh (by omega : offset o h < offset o j) hz hq hu r
  obtain ⟨M,N,b,a⟩ := W.take_mark o hk (by omega : offset o k < offset o j) hu hq hv s
  obtain ⟨X,Y,d,_⟩ := W.take_mark o kt tj hv hq hw a
  exact ⟨⟨L,P,M,X,Y,by rw [e,f,b,d]⟩⟩

#print axioms span
end Wheel
end GNRS.Flat
