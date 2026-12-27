import Proofs.Combinatorics.GNRSChannelAnnulusAlong

/-!
# Disjoint paths crossing a row of tiles

The seams of a tile are two prescribed sets of labels. Paths from
a strip meet each seam only at their allocated pin. In a tile cut
from an old channel they may run along a seam before leaving it.
At an interface one tight family is enough. Its endpoint also
lies on the corresponding path of the other family, so disjointness
there rules out all contacts with paths of different indices.
-/

namespace GNRS.Tiles
open SimpleGraph Set Disc List

variable {V : Type*} {G H : SimpleGraph V} {S T L M R : Set V} {d r s : ℕ}
  {x y z : ℕ → V}

structure Rails (G : SimpleGraph V) (S L R : Set V) (d : ℕ)
    (x y : ℕ → V) where
  path : ℕ → List V
  left : L ⊆ S
  right : R ⊆ S
  dis : Disjoint L R
  first : ∀ r ≤ d, x r ∈ L
  last : ∀ r ≤ d, y r ∈ R
  line : ∀ r ≤ d, Line G (x r) (y r) (path r)
  sub : ∀ r ≤ d, nodes (path r) ⊆ S
  apart : ∀ r ≤ d, ∀ s ≤ d, r ≠ s → Disjoint (nodes (path r)) (nodes (path s))

namespace Rails

variable (A : Rails G S L R d x y)

def TightL := ∀ r ≤ d, ∀ v ∈ A.path r, v ∈ L → v = x r

def TightR := ∀ r ≤ d, ∀ v ∈ A.path r, v ∈ R → v = y r

include A in
theorem diff (hr : r ≤ d) : x r ≠ y r :=
  fun e => Set.disjoint_left.mp A.dis (A.first r hr) (e.symm ▸ A.last r hr)

def flip : Rails G S R L d y x where
  path r := (A.path r).reverse
  left := A.right
  right := A.left
  dis := A.dis.symm
  first := A.last
  last := A.first
  line r hr := (A.line r hr).reverse
  sub r hr := by rw [nodes_reverse]; exact A.sub r hr
  apart r hr s hs ne := by rw [nodes_reverse,nodes_reverse]; exact A.apart r hr s hs ne

theorem tight_flip (l : A.TightL) (r : A.TightR) : A.flip.TightL ∧ A.flip.TightR :=
  ⟨fun i hi z h => r i hi z (List.mem_reverse.mp h),
    fun i hi z h => l i hi z (List.mem_reverse.mp h)⟩

variable (B : Rails H T R M d y z)

/-- Only one family has to meet the common seam in singletons. -/
theorem contact (tight : A.TightR ∨ B.TightL)
    (hr : r ≤ d) (hs : s ≤ d) {v : V} (a : v ∈ A.path r)
    (b : v ∈ B.path s) (m : v ∈ R) : r = s ∧ v = y r := by
  rcases tight with h|h
  · obtain rfl := h r hr v a m
    exact ⟨by_contra fun ne => Set.disjoint_left.mp (B.apart r hr s hs ne)
      (B.line r hr).start b,rfl⟩
  obtain rfl := h s hs v b m
  have e : r = s := by_contra fun ne =>
    Set.disjoint_left.mp (A.apart r hr s hs ne) a (A.line s hs).finish
  exact ⟨e,congrArg y e.symm⟩

/-- Append one more tile. Preserve both outer tightness guarantees
when present and retain the lists up to their common seam vertex. -/
theorem append (meet : S ∩ T = R) (tight : A.TightR ∨ B.TightL) :
    ∃ C : Rails (G ⊔ H) (S ∪ T) L M d x z,
      (A.TightL → C.TightL) ∧ (B.TightR → C.TightR) ∧
      ∀ i ≤ d, A.path i <+: C.path i ∧ B.path i <:+ C.path i ∧
        nodes (C.path i) = nodes (A.path i) ∪ nodes (B.path i) := by
  have common {v} (a : v ∈ S) (b : v ∈ T) : v ∈ R :=
    meet.subset ⟨a,b⟩
  have touch {v r s} (hr : r ≤ d) (hs : s ≤ d) (a : v ∈ A.path r)
      (b : v ∈ B.path s) : r = s ∧ v = y r :=
    A.contact B tight hr hs a b (common (A.sub r hr a) (B.sub s hs b))
  have step (i : ℕ) (hi : i ≤ d) :
      ∃ P, Line (G ⊔ H) (x i) (z i) P ∧ A.path i <+: P ∧ B.path i <:+ P ∧
        nodes P = nodes (A.path i) ∪ nodes (B.path i) := by
    have a := A.line i hi
    have b := B.line i hi
    have p : Line (G ⊔ H) (x i) (y i) (A.path i) :=
      ⟨a.first,a.last,a.chain.imp (fun _ _ e => .inl e),a.nd⟩
    exact p.join ⟨b.first,b.last,b.chain.imp (fun _ _ e => .inr e),b.nd⟩
      (fun _ m n => (touch hi hi m n).2)
  choose! P line keep using step
  have cover (i : ℕ) (hi : i ≤ d) : nodes (P i) = nodes (A.path i) ∪ nodes (B.path i) :=
    (keep i hi).2.2
  have dis : Disjoint L M := Set.disjoint_left.mpr fun _ l m =>
    Set.disjoint_left.mp A.dis l (common (A.left l) (B.right m))
  refine ⟨⟨P,A.left.trans subset_union_left,B.right.trans subset_union_right,dis,
    A.first,B.last,line,?_,?_⟩,?_,?_,keep⟩
  · intro i hi
    rw [cover _ hi]
    exact Set.union_subset_union (A.sub i hi) (B.sub i hi)
  · intro i hi j hj ne
    rw [cover _ hi,cover _ hj]
    apply Set.disjoint_left.mpr
    rintro v (m|m) (n|n)
    · exact Set.disjoint_left.mp (A.apart i hi j hj ne) m n
    · exact ne (touch hi hj m n).1
    · exact ne (touch hj hi n m).1.symm
    exact Set.disjoint_left.mp (B.apart i hi j hj ne) m n
  · intro h i hi v m l
    have k : v ∈ nodes (P i) := m
    rw [cover _ hi] at k
    exact h i hi v (k.resolve_right fun n =>
      Set.disjoint_left.mp A.dis l (common (A.left l) (B.sub i hi n))) l
  intro h i hi v m l
  have k : v ∈ nodes (P i) := m
  rw [cover _ hi] at k
  exact h i hi v (k.resolve_left fun n =>
    Set.disjoint_left.mp B.dis (common (A.sub i hi n) (B.right l)) l) l

#print axioms diff
#print axioms flip
#print axioms tight_flip
#print axioms contact
#print axioms append

end Rails
end GNRS.Tiles
