import Proofs.Combinatorics.GNRSTilesObstruction
import Proofs.Combinatorics.GNRSEarOrder

/-!
# Turning an alternating order into four disjoint rim branches

Use each marked site together with the open interval following
it. All four branches are nonempty, even for consecutive marks.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Depth Depth.Strip

universe u
variable {V : Type u} {G H : SimpleGraph V}
  {L M N W U O X Y : List V} {a b c d x y e f : V}
  {S T : Set V} {F : Set (List V)}
variable {A B C D E P Q R : Set V}

theorem four_arcs (h : [a,b,c,d] <+ L) :
    ∃ U W O N, L ~r four a U b W c O d N := by
  obtain ⟨l,m,r,rfl,al,cm⟩ := Disc.arcs h
  obtain ⟨w,U,rfl⟩ := List.append_of_mem al
  obtain ⟨W,O,rfl⟩ := List.append_of_mem cm
  refine ⟨U,W,O,r ++ w,?_⟩
  simpa [four] using (List.isRotated_append (l := w)
    (l' := a :: (U ++ b :: (W ++ c :: (O ++ d :: r)))))

theorem arc (step : ∀ x y, Step (Depth.segment a U b) x y → G.Adj x y) :
    (G.induce (nodes (a :: U))).Connected ∧ ∃ x ∈ nodes (a :: U), G.Adj x b := by
  constructor
  · apply chain_connected _ (by simp)
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro x y l r e
    exact step x y ((show Step (a :: U) x y from ⟨l,r,e⟩).append_left [b])
  have ne : a :: U ≠ [] := by simp
  let x := (a :: U).getLast ne
  have hx : x ∈ a :: U := List.getLast_mem ne
  have form : a :: U = (a :: U).dropLast ++ [x] := (dropLast_append_getLast ne).symm
  refine ⟨x,hx,step x b ⟨(a :: U).dropLast,[],?_⟩⟩
  change (a :: U) ++ [b] = _
  exact (congrArg (· ++ [b]) form).trans (List.append_assoc _ _ _)

/-- A partition of the perimeter expressed as sets, keeping
the endpoints and each of the four contacts. -/
theorem alternating (C : Round.Circuit G L) (ord : L ~r four a U b W c O d N)
    (excluded : Trace.TwoExcluded G) (spoke : ∀ x ∈ nodes L, G.Adj e x)
    (off : e ∉ S) (cross : Cross G S (nodes L) a b c d P Q) : False := by
  have nd := ord.nodup_iff.mp C.nd
  have edge (x y) : ((Step (Depth.segment a U b) x y ∨ Step (Depth.segment c O d) x y) ∨
      (Step (Depth.segment b W c) x y ∨ Step (Depth.segment d N a) x y)) → G.Adj x y :=
    fun h => C.edge (((four_steps nd).mpr h).rotate ord.symm)
  obtain ⟨ca,xa,ma,ea⟩ := arc (a := a) (U := U) (b := b)
    (fun x y h => edge x y (.inl (.inl h)))
  obtain ⟨cb,xb,mb,eb⟩ := arc (a := b) (U := W) (b := c)
    (fun x y h => edge x y (.inr (.inl h)))
  obtain ⟨cc,xc,mc,ec⟩ := arc (a := c) (U := O) (b := d)
    (fun x y h => edge x y (.inl (.inr h)))
  obtain ⟨cd,xd,md,ed⟩ := arc (a := d) (U := N) (b := a)
    (fun x y h => edge x y (.inr (.inr h)))
  have r : nodes L = nodes (a :: U) ∪ (nodes (b :: W) ∪
      (nodes (c :: O) ∪ nodes (d :: N))) := by
    rw [rotated_nodes ord,← nodes_append,← nodes_append,← nodes_append]
    simp [four]
  have sep := positions nd
  rw [Set.disjoint_union_left,Set.disjoint_union_right,Set.disjoint_union_right] at sep
  have ac : Disjoint (nodes (a :: U)) (nodes (c :: O)) := by
    have h : ((a :: U) ++ ((b :: W) ++ ((c :: O) ++ (d :: N)))).Nodup := by
      simpa [four] using nd
    exact Set.disjoint_left.mpr fun _ l m =>
      h.disjoint l (mem_append_right _ (mem_append_left _ m))
  have bd : Disjoint (nodes (b :: W)) (nodes (d :: N)) := by
    have h : ((a :: U) ++ ((b :: W) ++ ((c :: O) ++ (d :: N)))).Nodup := by
      simpa [four] using nd
    exact Set.disjoint_left.mpr fun _ l m =>
      (nodup_append'.mp h).2.1.disjoint l (mem_append_right _ m)
  exact obstruction excluded spoke off cross
    (by rw [r]; exact Set.subset_union_left)
    (by rw [r]; exact fun _ h => .inr (.inl h))
    (by rw [r]; exact fun _ h => .inr (.inr (.inl h)))
    (by rw [r]; exact fun _ h => .inr (.inr (.inr h)))
    mem_cons_self mem_cons_self mem_cons_self mem_cons_self ca cb cc cd
    ⟨sep.1.1,xa,ma,b,mem_cons_self,ea⟩ ⟨sep.2.1.symm,xb,mb,c,mem_cons_self,eb⟩
    ⟨sep.2.2,xc,mc,d,mem_cons_self,ec⟩ ⟨sep.1.2.symm,xd,md,a,mem_cons_self,ed⟩ ac bd

#print axioms four_arcs
#print axioms arc
#print axioms alternating

end GNRS.Tiles
