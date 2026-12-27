import Proofs.Combinatorics.GNRSChannelRingLayout
import Proofs.Combinatorics.GNRSChannelRingOpposite

/-!
# Opposite sectors from nonoverlapping intervals of columns

Assign each point of a sector rim to an old column. The two
horizontal arcs include at most their endpoint blocks and all
intervening blocks. The two stems use only their respective
columns. Hence disjoint closed intervals give disjoint sectors,
even when the two intervals are read from different cuts.
-/

namespace GNRS.Flat.Channel
open SimpleGraph Set Disc List Round Depth.Strip

variable {V : Type*} {G : SimpleGraph V} {n D a b : ℕ}
  {U : Channel G n D} {o i j o' i' j' u : Fin n}
  {A B O I P Q A' B' O' I' P' Q' : List V} {S : Set V}

/-- A closed interval of columns in the cyclic order read from o. -/
def closed (o i j : Fin n) :=
  {u : Fin n | offset o i ≤ offset o u ∧ offset o u ≤ offset o j}

/-- Include all of the terminal wheel block as well as the
half-open old column. -/
def fullColumn (U : Channel G n D) (a b : ℕ) (u : Fin n) :=
  U.column a b u ∪ nodes ((U.wheel b).block u)

theorem private_full (hb : 1 ≤ b) (bd : b ≤ D) :
    U.privatePath a b u ⊆ U.fullColumn a b u := by
  rintro z (rfl|m)
  · exact .inr (U.stop_block hb bd u)
  exact .inl m

theorem full_apart (U : Channel G n D) (bd : b ≤ D) (ne : i ≠ j) :
    Disjoint (U.fullColumn a b i) (U.fullColumn a b j) := by
  apply Set.disjoint_left.mpr
  rintro z (m|m) (t|t)
  · exact Set.disjoint_left.mp (U.columns bd ne) m t
  · exact Set.disjoint_left.mp (U.column_rim bd _) m ((U.wheel _).sub _ t)
  · exact Set.disjoint_left.mp (U.column_rim bd _) t ((U.wheel _).sub _ m)
  exact Set.disjoint_left.mp ((U.wheel _).apart _ _ ne) m t

variable [Fintype V] {D₀ : Column.Rotation G}
  {C : Sheet D₀ S (U.wheel a).rim} {H : Sheet D₀ S (U.wheel b).rim}
  (r : C.Cuts H (U.start a i) (U.start a j) (U.stop (b-1) i) (U.stop (b-1) j) A B O I P Q)
  (ab : a < b) (bd : b ≤ D) (ij : offset o i < offset o j)
  (west : nodes (Depth.segment (U.start a i) P (U.stop (b-1) i)) ⊆ U.privatePath a b i)
  (east : nodes (Depth.segment (U.start a j) Q (U.stop (b-1) j)) ⊆ U.privatePath a b j)
include r ab bd ij west east

theorem sector_vertex {z : V} (m : z ∈ nodes (U.sectorRim a b i j A O P Q)) :
    ∃ u ∈ closed o i j, z ∈ U.fullColumn a b u := by
  rw [sectorRim,Sheet.Cuts.nodes_quad] at m
  rcases m with (h|h)|(h|h)
  · obtain ⟨u,l,v,t⟩ := (U.wheel a).between_outer o ij (U.first _ (by omega) i)
      (U.first _ (by omega) j) r.outer h
    exact ⟨u,⟨l,v⟩,.inl ⟨a,le_rfl,ab,.inl t⟩⟩
  · obtain ⟨u,l,v,t⟩ := (U.wheel b).between_outer o ij (U.stop_block (by omega) bd i)
      (U.stop_block (by omega) bd j) r.inner h
    exact ⟨u,⟨l,v⟩,.inr t⟩
  · exact ⟨i,⟨le_rfl,ij.le⟩,private_full (by omega) bd
      (west (List.mem_cons_of_mem _ (List.mem_append_left _ h)))⟩
  exact ⟨j,⟨ij.le,le_rfl⟩,private_full (by omega) bd
    (east (List.mem_cons_of_mem _ (List.mem_append_left _ h)))⟩

/-- Each sector can use its own starting point for comparing
columns. The two selected intervals must miss even at the ends. -/
theorem sectors_disjoint
    (t : C.Cuts H (U.start a i') (U.start a j') (U.stop (b-1) i') (U.stop (b-1) j')
      A' B' O' I' P' Q')
    (ij' : offset o' i' < offset o' j')
    (west' : nodes (Depth.segment (U.start a i') P' (U.stop (b-1) i')) ⊆ U.privatePath a b i')
    (east' : nodes (Depth.segment (U.start a j') Q' (U.stop (b-1) j')) ⊆ U.privatePath a b j')
    (s : C.Split H r.sheet r.flip.sheet) (u : C.Split H t.sheet t.flip.sheet)
    (dis : Disjoint (closed o i j) (closed o' i' j')) :
    Disjoint r.sheet.face t.sheet.face := by
  refine r.opposite t s u (Set.disjoint_left.mpr ?_)
  intro z m n
  obtain ⟨x,l,h⟩ := sector_vertex r ab bd ij west east m
  obtain ⟨y,k,v⟩ := sector_vertex t ab bd ij' west' east' n
  have ne : x ≠ y := by
    rintro rfl
    exact Set.disjoint_left.mp dis l k
  exact Set.disjoint_left.mp (U.full_apart bd ne) h v

#print axioms private_full
#print axioms full_apart
#print axioms sector_vertex
#print axioms sectors_disjoint
end GNRS.Flat.Channel
