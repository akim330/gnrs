import Proofs.Combinatorics.GNRSExtractingPress
import Proofs.Combinatorics.GNRSExtractingArms
import Proofs.Combinatorics.GNRSStripGaps

/-!
# The two gaps beside the first strip

The rim of row c consists of the two ends of the strip and two gaps. The
gaps are named in the order in which they follow the ends, for a planar
strip and for a crosscap.

For a planar strip every deleted vertex lies on a path joining the two
gaps. The path was found in the search graph. It avoids the area of the
strip, and that area contains the strip and all dropped vertices. So the
path uses only kept vertices besides the deleted one.
-/

noncomputable section
open scoped Classical

namespace GNRS.Strip.Charged
open SimpleGraph Disc Flat List

variable {V : Type*} {G : SimpleGraph V} {S R D T : Set V} {p w h₀ k q t v : ℕ}
  {M : Belt G S p w h₀ k} {m : Marks M R} {W : Blocks w q} {i : Fin q} {Z : Finset V}
  {d₀ : Corners V} {X Y L : List V} {F : Set (List V)}

/-- The gaps for both types of strips. -/
theorem both_gaps (h : Charged m W Z i t v d₀ D T X Y F) (rev : Bool)
    (order : L ~r (arc (m.block true) 0 w ++ Channel.read rev (arc (m.block false) 0 w))) :
    ∃ A B : List V, 0 < A.length ∧ 0 < B.length ∧
      Depth.Surface.Same L (if rev then Depth.Strip.four d₀.a d₀.U d₀.b A d₀.c d₀.O d₀.r B
        else Depth.Strip.four d₀.a d₀.U d₀.b A d₀.r d₀.O.reverse d₀.c B) ∧
      (rev = true → (∀ j < i, ∀ u, Buffered W j u → ∀ e, m.pin e u.val ∈ B) ∧
        ∀ j, i < j → ∀ u, Buffered W j u → ∀ e, m.pin e u.val ∈ A) := by
  cases rev
  · have form (e : Bool) : m.face W i e = arc (m.block e) (W.left i-1) (W.right i+1+1) := by
      rw [Marks.face,W.low,W.high]
    have a := h.chosen.label.upper
    have b := h.chosen.label.lower
    rw [← form] at a b
    obtain ⟨I,J,top,_,q,_,_⟩ := edges true a
    obtain ⟨K,N,bot,_,r,_,_⟩ := edges false b
    refine ⟨J ++ K,N ++ I,by simp; omega,by simp; omega,.inl (order.trans ?_),nofun⟩
    change (arc (m.block true) 0 w ++ arc (m.block false) 0 w) ~r _
    rw [top,bot]
    simpa [Depth.Strip.four,Depth.segment] using
      (List.isRotated_append (l := I) (l' := Depth.segment d₀.a d₀.U d₀.b ++ J ++
        K ++ Depth.segment d₀.r d₀.O.reverse d₀.c ++ N))
  obtain ⟨A,B,g⟩ := h.gaps order
  exact ⟨A,B,g.first,g.second,g.order,fun _ => ⟨g.before,g.after⟩⟩

end GNRS.Strip.Charged

namespace GNRS.Tiles.Hosts
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip

universe u
variable {V : Type u} [Fintype V] {E H : SimpleGraph V} {N : List V} {T Z A T₀ : Set V}
  {n d c : ℕ} {a : Active E T Z N n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {box : Corners V} {X Y : List V} {F : Set (List V)}
  {p w h₀ k q r u c' : ℕ} {M : Belt H h.society p w h₀ k}
  {R : Set V} {m : Marks M R} {W : Blocks w q} {i : Fin q} {Z₀ : Finset V}
  {U : Channel H n r} {z : V}

/-- A path in the search graph through a deleted vertex, read in the
compressed cell. -/
theorem bypass (g : Hosts a h H (M.pay W Z₀ i : Set V)) (same : R = nodes (a.U.wheel c).rim)
    (e : Insert H h.society (nodes (a.U.wheel c).rim) (M.pay W Z₀ i : Set V) box A T₀ X Y F)
    (inside : T₀ ∪ ((h.society \ (M.pay W Z₀ i : Set V)) \ A) ⊆ M.area W i Z₀)
    (y : Bypass U c' m W Z₀ i u z) (depth : u < c') {A₁ A₂ : List V}
    (before : ∀ j < i, ∀ v, Buffered W j v → ∀ s, m.pin s v.val ∈ A₂)
    (after : ∀ j, i < j → ∀ v, Buffered W j v → ∀ s, m.pin s v.val ∈ A₁) :
    ∃ x ∈ A₁, ∃ y ∈ A₂, ∃ Q, Line (internal E T) x y Q ∧ z ∈ Q ∧
      nodes Q ⊆ insert z ((A ∩ T ∪ h.core) ∩ h.society) ∧
      nodes Q ∩ nodes (a.U.wheel c).rim = {x,y} ∧ Disjoint (nodes Q) T₀ := by
  subst same
  obtain ⟨Q,l,eq,_,_⟩ := y.line (r := 0) depth
  have low : nodes Q ⊆ h.society := eq ▸ y.place
  -- All its edges are edges of the cell.
  have l' : Line (internal E T) y.start y.finish Q :=
    ⟨l.first,l.last,l.chain.imp_of_mem_imp
      (fun _ _ s t f => (g.back (low s) (low t) f).1.1),l.nd⟩
  have ends := y.ends
  rw [← eq] at ends
  have first : y.start ∈ T := core_cell h (h.rim (ends.symm.subset (.inl rfl)).2)
  have cell : nodes Q ⊆ T :=
    stay (chain_connected l'.chain (List.ne_nil_of_mem l'.start)) l'.start first
      fun _ _ _ _ _ f => f.2.2
  refine ⟨y.finish,after _ y.late _ y.right.inc _,y.start,before _ y.early _ y.left.inc _,
    Q.reverse,l'.reverse,List.mem_reverse.mpr (eq.symm.subset y.mem),?_,?_,?_⟩
  · rw [nodes_reverse,g.kept e]
    intro x hx
    by_cases ne : x = z
    · exact .inl ne
    refine .inr ⟨?_,cell hx⟩
    have sup : x ∈ y.support := eq.subset hx
    -- A dropped vertex would lie in the area of the strip.
    by_contra out
    have live : x ∉ (M.pay W Z₀ i : Set V) := fun b =>
      ne (y.unique.subset ⟨sup,M.paid W Z₀ i b⟩)
    exact Set.disjoint_left.mp y.avoids sup (inside (.inr ⟨⟨low hx,live⟩,out⟩))
  · rw [nodes_reverse,ends,Set.pair_comm]
  rw [nodes_reverse,eq]
  exact y.avoids.mono_right (Set.subset_union_left.trans inside)

/-- The search graph and the charged vertices satisfy all requirements
for the compression, if the charged vertices avoid the core. -/
theorem of_paid (le : h.rest ≤ H)
    (back : ∀ ⦃x y⦄, x ∈ h.society → y ∈ h.society → H.Adj x y → h.rest.Adj x y)
    (live : ∀ ⦃x y⦄, (internal E T).Adj x y → x ∉ Z)
    (off : Disjoint h.core (M.pay W Z₀ i : Set V)) :
    Hosts a h H (M.pay W Z₀ i : Set V) := by
  refine ⟨le,back,live,?_,off⟩
  intro x hx
  obtain ⟨_,s,y,hy,f⟩ := Finset.mem_filter.mp hx
  exact (back s (Belt.inside_area hy).1 f).1.1.2.1

#print axioms GNRS.Strip.Charged.both_gaps
#print axioms bypass
#print axioms of_paid

end GNRS.Tiles.Hosts
