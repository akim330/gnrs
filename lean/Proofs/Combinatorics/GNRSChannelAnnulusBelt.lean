import Proofs.Combinatorics.GNRSChannelAnnulusBars

/-!
# A marked belt from one or two channels

A single wheel is cut into two banks at a common starting column
and at the first selected position of the second bank. Two wheels
use independent cuts. In both cases the folded order of the second
bank may be reversed, the complete old rims are recovered by rotation,
and the bar paths are the very lists supplied by the caller.
-/

namespace GNRS.Flat.Channel
open SimpleGraph Disc Set Strip List

variable {V : Type*} {G : SimpleGraph V} {S : Set V}
  {n d n' d' w k a a' p : ℕ} {C : Channel G n d} {T : Channel G n' d'}
  {o : Fin n} {b : Fin n'} {f q : Fin w → Fin n} {j : Fin w → Fin n'}
  {rev : Bool} {P : Fin w → List V}

private theorem read_nodes {L Q : List V} (h : L ~r read rev Q) :
    nodes L = nodes Q := by
  rw [← nodes_read rev Q]
  ext
  exact h.mem_iff

/-- Both ordered banks lie on the same active wheel. The first bank
is forward. The second is forward for rev=false and backward for
rev=true. No space between them needs to be reserved. -/
theorem Ready.one (h : C.Ready S a k) (room : 6*p+3 ≤ k) (hw : 0 < w)
    (up : StrictMono (Bend.clock o ∘ f)) (down : Sorted o q rev)
    (before : ∀ i j, Bend.clock o (f i) < Bend.clock o (q j))
    (bars : Bars G S (nodes (C.wheel a).rim) (C.stop (a-1) ∘ f) (C.stop (a-1) ∘ q) P) :
    ∃ (M : Belt G S p w (2*k+1) k) (m : Marks M (nodes (C.wheel a).rim)),
      C.Assigned a f false (m.pin true) (m.block true) ∧
      C.Assigned a q rev (m.pin false) (m.block false) ∧
      (∀ i : Fin w, m.bar i.val = P i) ∧
      (C.wheel a).rim ~r (arc (m.block true) 0 w ++ read rev (arc (m.block false) 0 w)) := by
  obtain ⟨u,_,least⟩ := Finset.univ.exists_min_image (fun j => offset o (q j))
    ⟨⟨0,hw⟩,Finset.mem_univ _⟩
  let cut := offset o (q u)
  have end' : cut ≤ n := (offset_lt _ _).le
  obtain ⟨Q,A,sa,first,fa⟩ := h.assign hw (show Sorted o f false from up) end'
    (l := 0) (fun i => ⟨Nat.zero_le _,offset_mono _ (before i u)⟩)
  obtain ⟨F,B,sb,second,fb⟩ := h.assign hw down (l := cut) le_rfl
    (fun i => ⟨least i (Finset.mem_univ _),offset_lt _ _⟩)
  have dis := (Q.wings_apart h F).mono sa sb
  have rot : (C.wheel a).rim ~r (A.rim ++ read rev B.rim) := by
    change A.rim = _ at fa
    rw [fa,fb,Wheel.run,Wheel.run,arc_add _ (Nat.zero_le cut) end']
    exact (C.wheel a).rotation o
  have rim : nodes (C.wheel a).rim = nodes A.rim ∪ nodes B.rim := by
    have eq : nodes (C.wheel a).rim = nodes (A.rim ++ read rev B.rim) := by
      ext
      exact rot.mem_iff
    rw [eq,nodes_append,nodes_read]
  obtain ⟨M,m,x,y,z,t,bar⟩ := bars.belt dis rim first.eq second.eq room
  refine ⟨M,m,?_,?_,bar,?_⟩
  · rw [z,x]
    exact first
  · rw [t,y]
    exact second
  rw [x,y]
  exact rot

/-- The two active wheels may have different sizes and may start
at unrelated levels of their respective channels. -/
theorem Ready.two (h : C.Ready S a k) (h' : T.Ready S a' k) (room : 6*p+3 ≤ k)
    (hw : 0 < w) (off : Disjoint (C.band a k) (T.band a' k))
    (up : StrictMono (Bend.clock o ∘ f)) (down : Sorted b j rev)
    (bars : Bars G S (nodes (C.wheel a).rim ∪ nodes (T.wheel a').rim)
      (C.stop (a-1) ∘ f) (T.stop (a'-1) ∘ j) P) :
    ∃ (M : Belt G S p w (2*k+1) k)
      (m : Marks M (nodes (C.wheel a).rim ∪ nodes (T.wheel a').rim)),
      C.Assigned a f false (m.pin true) (m.block true) ∧
      T.Assigned a' j rev (m.pin false) (m.block false) ∧
      (∀ i : Fin w, m.bar i.val = P i) ∧
      (C.wheel a).rim ~r arc (m.block true) 0 w ∧
      (T.wheel a').rim ~r read rev (arc (m.block false) 0 w) := by
  obtain ⟨Q,A,sa,first,fa⟩ := h.assign hw (show Sorted o f false from up) le_rfl
    (l := 0) (fun i => ⟨Nat.zero_le _,offset_lt _ _⟩)
  obtain ⟨F,B,sb,second,fb⟩ := h'.assign hw down le_rfl
    (l := 0) (fun i => ⟨Nat.zero_le _,offset_lt _ _⟩)
  have dis := off.mono (sa.trans (Q.foot h)) (sb.trans (F.foot h'))
  have upper : (C.wheel a).rim ~r read false A.rim := by
    rw [fa]
    exact (C.wheel a).rotation o
  have lower : (T.wheel a').rim ~r read rev B.rim := by
    rw [fb]
    exact (T.wheel a').rotation b
  have rim : nodes (C.wheel a).rim ∪ nodes (T.wheel a').rim = nodes A.rim ∪ nodes B.rim := by
    rw [read_nodes upper,read_nodes lower]
  obtain ⟨M,m,x,y,z,t,bar⟩ := bars.belt dis rim first.eq second.eq room
  refine ⟨M,m,?_,?_,bar,?_,?_⟩
  · rw [z,x]
    exact first
  · rw [t,y]
    exact second
  · rw [x]
    exact upper
  rw [y]
  exact lower

#print axioms Ready.one
#print axioms Ready.two

end GNRS.Flat.Channel
