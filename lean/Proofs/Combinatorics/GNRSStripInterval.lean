import Proofs.Combinatorics.GNRSStripSurvey

/-!
# The two intervals between selected radial paths

At a given level each radial path occupies an entire interval
of its wheel block. Cutting out these two intervals leaves a
middle arc and a complementary arc. The middle one fits inside
the angular span of the two chosen columns, including endpoints.
The opposite arc contains every column outside that span.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {o i j k : Fin n}
    {W : Wheel G n} {B E L Y : Set V}

def spread (o i j : Fin n) : Set (Fin n) :=
  {k | min (offset o i) (offset o j) ≤ offset o k ∧
       offset o k ≤ max (offset o i) (offset o j)}

def strictSpread (o i j : Fin n) : Set (Fin n) :=
  {k | min (offset o i) (offset o j) < offset o k ∧
       offset o k < max (offset o i) (offset o j)}

def sector (W : Wheel G n) (o i j : Fin n) :=
  {x | ∃ k ∈ spread o i j, x ∈ (W.block k)}

/-- All graph and order facts used for the horizontal cuts. -/
structure Panel (W : Wheel G n) (o i j : Fin n) (B E L Y : Set V) : Prop where
  cover : nodes W.rim = B ∪ L ∪ E ∪ Y
  clear : Disjoint L (B ∪ E)
  away : Disjoint (B ∪ L ∪ E) Y
  middle : L.Nonempty → (G.induce L).Connected
  full : (B ∪ L ∪ E).Nonempty → (G.induce (B ∪ L ∪ E)).Connected
  remote : Y.Nonempty → (G.induce Y).Connected
  small : L ⊆ sector W o i j
  has : ∀ k ∈ strictSpread o i j, nodes (W.block k) ⊆ L
  outside : ∀ k ∉ spread o i j, nodes (W.block k) ⊆ Y

namespace Panel

lemma symm (s : Panel W o i j B E L Y) : Panel W o j i E B L Y := by
  have e : E ∪ L ∪ B = B ∪ L ∪ E := by ac_rfl
  refine ⟨by rw [s.cover,e],by rw [union_comm]; exact s.clear,
    by rw [e]; exact s.away,s.middle,?_,s.remote,?_,?_,?_⟩
  · rw [e]; exact s.full
  · simpa only [sector,spread,min_comm (offset o i),max_comm (offset o i)] using s.small
  · simpa only [strictSpread,min_comm (offset o i),max_comm (offset o i)] using s.has
  simpa only [spread,min_comm (offset o i),max_comm (offset o i)] using s.outside

private lemma conn {A : List V} (h : A.IsChain G.Adj) (m : (nodes A).Nonempty) :
    (G.induce (nodes A)).Connected :=
  chain_connected h (fun e => by simp [e] at m)

private lemma rotated_chain {A : List V} (h : W.rim ~r A) : A.IsChain G.Adj := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  intro x y L R eq
  exact W.circuit.edge ((show Step A x y from ⟨L,R,eq⟩).next.rotate h.symm)

private lemma split {A C M O : List V} (rot : W.rim ~r (A ++ M ++ C ++ O))
    (small : nodes M ⊆ sector W o i j)
    (has : ∀ k ∈ strictSpread o i j, nodes (W.block k) ⊆ nodes M)
    (outside : ∀ k ∉ spread o i j, nodes (W.block k) ⊆ nodes O) :
    Panel W o i j (nodes A) (nodes C) (nodes M) (nodes O) := by
  have chain := rotated_chain rot
  have neat := rot.nodup_iff.mp W.neat
  obtain ⟨first,_,no⟩ := List.nodup_append'.mp neat
  obtain ⟨start,_,n⟩ := List.nodup_append'.mp first
  have p := (List.nodup_append'.mp start).2.2
  refine ⟨?_,?_,?_,conn chain.left_of_append.left_of_append.right_of_append,?_,
    conn chain.right_of_append,small,has,outside⟩
  · rw [← nodes_append,← nodes_append,← nodes_append]
    ext x
    exact rot.mem_iff
  · apply Set.disjoint_left.mpr
    rintro x m (a|c)
    · exact p a m
    exact n (List.mem_append_right _ m) c
  · rw [← nodes_append,← nodes_append]
    exact Set.disjoint_left.mpr fun _ m => no m
  rw [← nodes_append,← nodes_append]
  exact conn chain.left_of_append

private lemma forward {A C : List V} (h : offset o i < offset o j)
    (a : A <:+: W.block i) (c : C <:+: W.block j) :
    ∃ L Y, Panel W o i j (nodes A) (nodes C) L Y := by
  obtain ⟨a,b,p⟩ := a
  obtain ⟨c,d,q⟩ := c
  let f := fun t => W.block (spin o t)
  let left := arc f 0 (offset o i)
  let mid := arc f (offset o i+1) (offset o j)
  let right := arc f (offset o j+1) n
  have jn := offset_lt o j
  have first : f (offset o i) = a ++ A ++ b := by
    unfold f
    rw [spin_offset]
    exact p.symm
  have last : f (offset o j) = c ++ C ++ d := by
    unfold f
    rw [spin_offset]
    exact q.symm
  have all : W.rim ~r ((left ++ a) ++ (A ++ b ++ mid ++ c ++ C ++ d ++ right)) := by
    apply (W.rotation o).trans
    change arc f 0 n ~r _
    rw [arc_split f (Nat.zero_le (offset o i)) (by omega),first,
      arc_split f h jn,last]
    simp [left,mid,right,List.append_assoc]
    exact List.IsRotated.refl _
  have rot := all.trans (List.isRotated_append ..)
  refine ⟨nodes (b ++ mid ++ c),nodes (d ++ right ++ left ++ a),split ?_ ?_ ?_ ?_⟩
  · simpa only [List.append_assoc] using rot
  · intro x m
    simp only [mem_nodes,List.mem_append] at m
    rcases m with (m|m)|m
    · exact ⟨i,by simp [spread,h.le],p ▸ List.mem_append_right _ m⟩
    · obtain ⟨t,l,r,b⟩ := arc_mem.mp m
      refine ⟨spin o t,?_,b⟩
      have e : offset o (spin o t) = t := by
        unfold offset
        rw [spin_clock o (by omega)]
        omega
      simp only [spread,mem_ofPred_eq,e]
      omega
    exact ⟨j,by simp [spread,h.le],q ▸ List.mem_append_left _ (List.mem_append_left _ m)⟩
  · intro k m x b
    simp only [strictSpread,mem_ofPred_eq] at m
    exact List.mem_append_left _ (List.mem_append_right _
      (arc_mem.mpr ⟨offset o k,by omega,by omega,by simpa [f,spin_offset] using b⟩))
  intro k m x b
  simp only [spread,mem_ofPred_eq] at m
  have bound := offset_lt o k
  refine List.mem_append_left _ ?_
  by_cases u : offset o k < offset o i
  · exact List.mem_append_right _
      (arc_mem.mpr ⟨offset o k,Nat.zero_le _,u,by simpa [f,spin_offset] using b⟩)
  exact List.mem_append_left _ (List.mem_append_right _
    (arc_mem.mpr ⟨offset o k,by omega,bound,by simpa [f,spin_offset] using b⟩))

lemma exists_panel (o : Fin n) (ne : i ≠ j)
    (a : ∃ A, A <:+: W.block i ∧ nodes A = B) (c : ∃ C, C <:+: W.block j ∧ nodes C = E) :
    ∃ L Y, Panel W o i j B E L Y := by
  obtain ⟨A,a,rfl⟩ := a
  obtain ⟨C,c,rfl⟩ := c
  rcases lt_trichotomy (offset o i) (offset o j) with lt | eq | gt
  · exact forward lt a c
  · exact (ne (by simpa only [spin_offset] using congrArg (spin o) eq)).elim
  obtain ⟨L,Y,p⟩ := forward gt c a
  exact ⟨L,Y,p.symm⟩

lemma on_rim (s : Panel W o i j B E L Y) : L ⊆ nodes W.rim := by
  rw [s.cover]
  exact fun _ m => .inl (.inl (.inr m))

lemma closed (s : Panel W o i j B E L Y) : B ∪ L ∪ E ⊆ nodes W.rim := by
  rw [s.cover]
  exact subset_union_left

lemma far (s : Panel W o i j B E L Y) : Y ⊆ nodes W.rim := by
  rw [s.cover]
  exact subset_union_right

end Panel

#print axioms spread
#print axioms strictSpread
#print axioms sector
#print axioms Panel
#print axioms Panel.symm
#print axioms Panel.exists_panel
#print axioms Panel.on_rim
#print axioms Panel.closed
#print axioms Panel.far

end GNRS.Strip
