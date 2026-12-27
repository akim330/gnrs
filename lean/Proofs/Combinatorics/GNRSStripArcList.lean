import Proofs.Combinatorics.GNRSStripWindow

/-!
# Contiguous runs of rim blocks

All indexing here uses half-open intervals of columns. An arc of
the rim concatenates the blocks in these columns. We isolate a
subarc between two interior pins without losing the outer blocks,
whose complete lists will supply the order of the guard endpoints.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Set List

variable {V : Type*} {l i j r : ℕ} {x y : V} {f : ℕ → List V}

def indices (l r : ℕ) := List.range' l (r-l)

lemma mem_indices : i ∈ indices l r ↔ l ≤ i ∧ i < r := by
  unfold indices
  rw [List.mem_range']
  simp only [one_mul]
  constructor
  · rintro ⟨t,s,e⟩
    omega
  rintro ⟨u,v⟩
  exact ⟨i-l,by omega,by omega⟩

lemma indices_add (li : l ≤ i) (ir : i ≤ r) : indices l i ++ indices i r = indices l r := by
  have a := List.range'_append (s := l) (m := i-l) (n := r-i) (step := 1)
  rwa [one_mul,show l + (i-l) = i by omega,show i-l+(r-i) = r-l by omega] at a

def arc (f : ℕ → List V) (l r : ℕ) := (indices l r).flatMap f

lemma arc_mem : x ∈ arc f l r ↔ ∃ i, l ≤ i ∧ i < r ∧ x ∈ f i := by
  simp only [arc,List.mem_flatMap,mem_indices,and_assoc]

lemma arc_add (f : ℕ → List V) (li : l ≤ i) (ir : i ≤ r) :
    arc f l i ++ arc f i r = arc f l r := by
  rw [arc,arc,← List.flatMap_append,indices_add li ir]
  rfl

lemma arc_single (f : ℕ → List V) (i : ℕ) : arc f i (i+1) = f i := by
  simp [arc,indices,List.range'_succ]

lemma arc_split (f : ℕ → List V) (li : l ≤ i) (ir : i < r) :
    arc f l r = arc f l i ++ f i ++ arc f (i+1) r := by
  rw [← arc_single f i,arc_add f li (by omega),arc_add f (by omega) ir]

lemma arc_pair (li : l ≤ i) (ij : i < j) (jr : j < r) (hx : x ∈ f i) (hy : y ∈ f j) :
    [x,y] <+ arc f l r := by
  rw [← arc_add f (li.trans ij.le) jr.le]
  exact (List.singleton_sublist.mpr (arc_mem.mpr ⟨i,li,ij,hx⟩)).append
    (List.singleton_sublist.mpr (arc_mem.mpr ⟨j,le_rfl,jr,hy⟩))

lemma arc_neat (nd : ∀ i, l ≤ i → i < r → (f i).Nodup)
    (dis : ∀ i j, l ≤ i → i < j → j < r → Disjoint (nodes (f i)) (nodes (f j))) :
    (arc f l r).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i m => nd i (mem_indices.mp m).1 (mem_indices.mp m).2,?_⟩
  have sep : List.Pairwise (· < ·) (indices l r) := List.pairwise_lt_range' 1
  refine sep.imp_of_mem (fun {i j} hi hj h _ x y => ?_)
  exact Set.disjoint_left.mp (dis i j (mem_indices.mp hi).1 h (mem_indices.mp hj).2) x y

/-- The interval between the two named pin positions is contained
in their column interval, while all strictly earlier and later
columns lie outside it. -/
theorem between_pins (li : l ≤ i) (ij : i < j) (jr : j < r)
    (hx : x ∈ f i) (hy : y ∈ f j) :
    ∃ L P R, arc f l r = L ++ Depth.segment x P y ++ R ∧
      arc f l i <+ L ∧ arc f (j+1) r <+ R ∧
      nodes (Depth.segment x P y) ⊆ nodes (arc f i (j+1)) := by
  obtain ⟨a,b,h⟩ := List.append_of_mem hx
  obtain ⟨c,d,e⟩ := List.append_of_mem hy
  refine ⟨arc f l i ++ a,b ++ arc f (i+1) j ++ c,d ++ arc f (j+1) r,?_,
    List.sublist_append_left ..,List.sublist_append_right ..,?_⟩
  · rw [arc_split f li (by omega),arc_split f (show i+1 ≤ j from ij) jr]
    simp [Depth.segment,h,e]
  have eq := arc_add f (show i ≤ j by omega) (show j ≤ j+1 by omega)
  rw [arc_single,← arc_add f (i := i+1) (l := i) (r := j) (by omega) ij,
    arc_single] at eq
  rw [← eq,h,e]
  intro v m
  simp only [mem_nodes,Depth.segment,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m ⊢
  tauto

#print axioms indices
#print axioms mem_indices
#print axioms indices_add
#print axioms arc
#print axioms arc_mem
#print axioms arc_add
#print axioms arc_single
#print axioms arc_split
#print axioms arc_pair
#print axioms arc_neat
#print axioms between_pins
end GNRS.Strip
