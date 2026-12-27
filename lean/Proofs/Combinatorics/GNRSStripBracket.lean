import Proofs.Combinatorics.GNRSStripInterval

/-!
# The order test on one bank

Rotate the active circuit to the first of the two spare columns.
The local list is bracketed by their pins, with all unused columns
and all of the other bank on the complementary interval.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G P : SimpleGraph V} {L A B : List V}
    {l r w : ℕ} {b : ℕ → List V} {x y : V}

/-- Vertices coming from the unused columns of one active rim. -/
def remote (b : ℕ → List V) (l r w : ℕ) (B : List V) :=
  nodes (arc b (r+1) w ++ B ++ arc b 0 l)

/-- Orientation of the other bank is immaterial to this test. -/
structure Bracket (P : SimpleGraph V) (A : List V) (O : Set V) (x y : V) : Prop where
  clear : Clear P Set.univ (A ++ [y])
  away : ∀ z ∈ O, Clear P Set.univ (x :: (A ++ [y,z]))

lemma bracket (lt : l < r) (hi : r < w) (hx : x ∈ b l) (hy : y ∈ b r)
    (h : Clear P Set.univ (arc b 0 w ++ B)) :
    Bracket P (arc b (l+1) r) (remote b l r w B) x y := by
  let A := arc b (l+1) r
  let C := arc b (r+1) w ++ B ++ arc b 0 l
  have order : Clear P Set.univ (b l ++ A ++ b r ++ C) := by
    have e : arc b 0 w ++ B = arc b 0 l ++
        (b l ++ A ++ b r ++ arc b (r+1) w ++ B) := by
      rw [arc_split b (Nat.zero_le l) (by omega),arc_split b lt hi]
      simp only [A,List.append_assoc]
    rw [e] at h
    simpa only [C,List.append_assoc] using h.rotate
  have sub : [x] ++ A ++ [y] ++ C <+ b l ++ A ++ b r ++ C :=
    (((List.singleton_sublist.mpr hx).append (List.Sublist.refl A)).append
      (List.singleton_sublist.mpr hy)).append (List.Sublist.refl C)
  refine ⟨?_,?_⟩
  · intro a b c d k
    exact order ((List.sublist_append_of_sublist_left
      (List.sublist_append_of_sublist_right k : [a,b,c,d] <+
        [x] ++ (A ++ [y]))).trans (by simpa only [List.append_assoc] using sub))
  intro z hz a b c d k
  have q := (((List.Sublist.refl [x]).append (List.Sublist.refl A)).append
    (List.Sublist.refl [y])).append (List.singleton_sublist.mpr (show z ∈ C from hz))
  exact order (k.trans (by simpa only [List.append_assoc,List.singleton_append,List.cons_append,
    List.nil_append] using (q.trans sub)))

lemma remote_left {i : ℕ} (h : i < l) (m : x ∈ b i) : x ∈ remote b l r w B :=
  List.mem_append_right _ (arc_mem.mpr ⟨i,Nat.zero_le _,h,m⟩)

lemma remote_right {i : ℕ} (h : r < i) (hi : i < w) (m : x ∈ b i) :
    x ∈ remote b l r w B :=
  List.mem_append_left _ (List.mem_append_left _ (arc_mem.mpr ⟨i,h,hi,m⟩))

lemma remote_other : nodes B ⊆ remote b l r w B :=
  fun _ m => List.mem_append_left _ (List.mem_append_right _ m)

variable {n : ℕ} {o : Fin n} {f : Fin w → Fin n} {rev : Bool} {i j k t : Fin w}

lemma sorted_span (h : Channel.Sorted o f rev) :
    StrictMono (offset o ∘ f) ∨ StrictAnti (offset o ∘ f) := by
  cases rev
  · exact .inl fun _ _ lt => offset_mono o
      ((show StrictMono (Bend.clock o ∘ f) from h) lt)
  exact .inr fun _ _ lt => offset_mono o ((show StrictAnti (Bend.clock o ∘ f) from h) lt)

lemma sorted_inside (h : Channel.Sorted o f rev) (ij : i < j) (jk : j < k) :
    f j ∈ strictSpread o (f i) (f k) := by
  simp only [strictSpread,mem_ofPred_eq]
  rcases sorted_span h with e | e <;> have a := e ij <;> have b := e jk <;>
    simp only [Function.comp_apply] at a b <;> omega

lemma sorted_outside (h : Channel.Sorted o f rev) (ij : i < j) (jk : j < k) :
    f i ∉ spread o (f j) (f k) := by
  simp only [spread,mem_ofPred_eq]
  rcases sorted_span h with e | e <;> have a := e ij <;> have b := e jk <;>
    simp only [Function.comp_apply] at a b <;> omega

lemma sorted_dis (h : Channel.Sorted o f rev) (ij : i < j) (jk : j < k) (kt : k < t) :
    Disjoint (spread o (f i) (f j)) (spread o (f k) (f t)) := by
  apply Set.disjoint_left.mpr
  simp only [spread,mem_ofPred_eq]
  rcases sorted_span h with e | e <;> have a := e ij <;> have b := e jk <;> have c := e kt <;>
    simp only [Function.comp_apply] at a b c <;> intro <;> omega

#print axioms remote
#print axioms Bracket
#print axioms bracket
#print axioms remote_left
#print axioms remote_right
#print axioms remote_other
#print axioms sorted_span
#print axioms sorted_inside
#print axioms sorted_outside
#print axioms sorted_dis
end GNRS.Strip
