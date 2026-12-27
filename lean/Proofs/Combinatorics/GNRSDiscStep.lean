import Proofs.Combinatorics.GNRSDiscPolygon

/-!
# Splitting directed boundary edges between two arcs

Step omits the closing edge of a list. The edges of a simple cyclic
list partition between either pair of complementary oriented arcs.
We use uniqueness of the successor for the converse direction.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph List

variable {V : Type*} {G : SimpleGraph V} {L M P O : List V} {x y a c : V}

/-- A directed step of a linearly listed path. -/
def Step (L : List V) (x y : V) : Prop := ∃ l r, L = l ++ x :: y :: r

namespace Step

lemma next (h : Step L x y) : Next L x y := by
  obtain ⟨l,r,rfl⟩ := h
  exact Next.open_arc _ _ _ _

lemma left (h : Step L x y) : x ∈ L := h.next.left

lemma right (h : Step L x y) : y ∈ L := h.next.right

lemma sublist (h : Step L x y) : [x,y] <+ L := by
  obtain ⟨l,r,rfl⟩ := h
  exact List.sublist_append_of_sublist_right (by simp)

lemma rel (h : Step L x y) {R : V → V → Prop} (chain : L.IsChain R) : R x y := by
  obtain ⟨l,r,e⟩ := h
  exact List.isChain_iff_forall_rel_of_append_cons_cons.mp chain e

lemma reverse (h : Step L x y) : Step L.reverse y x := by
  obtain ⟨l,r,rfl⟩ := h
  exact ⟨r.reverse,l.reverse,by simp⟩

lemma append_left (h : Step L x y) (M : List V) : Step (L ++ M) x y := by
  obtain ⟨l,r,rfl⟩ := h
  exact ⟨l,r ++ M,by simp⟩

lemma append_right (h : Step L x y) (M : List V) : Step (M ++ L) x y := by
  obtain ⟨l,r,rfl⟩ := h
  exact ⟨M ++ l,r,by simp⟩

lemma out (h : x ∈ L) (last : ∃ l, L = l ++ [c]) (ne : x ≠ c) :
    ∃ y, Step L x y := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem h
  obtain ⟨t,e⟩ := last
  cases r with
  | nil =>
    have eq : x = c := by simpa using congrArg List.getLast? e
    exact (ne eq).elim
  | cons y s => exact ⟨y,l,s,rfl⟩

end Step

lemma path_form (first : ∃ T, P = a :: T) (last : ∃ T, P = T ++ [c]) (ne : a ≠ c) :
    ∃ T, P = a :: (T ++ [c]) := by
  obtain ⟨l,rfl⟩ := last
  obtain ⟨t,f⟩ := first
  cases l with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at f
    exact (ne f.1.symm).elim
  | cons x l =>
    have eq : x = a := (List.cons.inj (show x :: (l ++ [c]) = a :: t from f)).1
    exact ⟨l, by simp [eq]⟩

lemma other_step (form : P = a :: (M ++ [c])) (h : Step (c :: (O ++ [a])) x y) :
    Next (P ++ O) x y := by
  have rot : (P ++ O) ~r ((c :: (O ++ [a])) ++ M) := by
    simpa [form] using (List.isRotated_append (l := a :: M) (l' := c :: O))
  exact (h.append_left M).next.rotate rot.symm

lemma next_split (nd : (P ++ O).Nodup) (first : ∃ T, P = a :: T)
    (last : ∃ T, P = T ++ [c]) (ne : a ≠ c) :
    Next (P ++ O) x y ↔ Step P x y ∨ Step (c :: (O ++ [a])) x y := by
  obtain ⟨M,e⟩ := path_form first last ne
  refine ⟨?_, fun h => h.elim (fun s => (s.append_left O).next) (other_step e)⟩
  intro h
  by_cases k : x ∈ P ∧ x ≠ c
  · obtain ⟨z,s⟩ := Step.out k.1 last k.2
    have yz := h.succ (s.append_left O).next nd
    exact .inl (yz ▸ s)
  have xc : x = c ∨ x ∈ O := by
    rcases List.mem_append.mp h.left with xp|xo
    · exact .inl (by_contra fun n => k ⟨xp,n⟩)
    · exact .inr xo
  have na : x ≠ a := by
    intro eq
    exact k ⟨eq ▸ (show a ∈ P by simp [e]),eq ▸ ne⟩
  have hx : x ∈ c :: (O ++ [a]) := by
    rcases xc with rfl|xo
    · simp
    · simp [xo]
  obtain ⟨z,s⟩ := Step.out hx ⟨c :: O,rfl⟩ na
  have yz := h.succ (other_step e s) nd
  exact .inr (yz ▸ s)

lemma next_arcs (nd : (a :: (M ++ c :: O)).Nodup) :
    Next (a :: (M ++ c :: O)) x y ↔
      Step (a :: (M ++ [c])) x y ∨ Step (c :: (O ++ [a])) x y := by
  have ne : a ≠ c := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
  have k : ((a :: (M ++ [c])) ++ O).Nodup := by simpa using nd
  simpa using (next_split (x := x) (y := y) k ⟨_,rfl⟩ ⟨a :: M,rfl⟩ ne)

#print axioms Step.next
#print axioms Step.left
#print axioms Step.right
#print axioms Step.sublist
#print axioms Step.rel
#print axioms Step.reverse
#print axioms Step.append_left
#print axioms Step.append_right
#print axioms Step.out
#print axioms path_form
#print axioms other_step
#print axioms next_split
#print axioms next_arcs
end GNRS.Disc
