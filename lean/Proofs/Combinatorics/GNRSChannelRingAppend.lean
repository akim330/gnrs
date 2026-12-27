import Proofs.Combinatorics.GNRSChannelRingChannel

/-!
# Carrying a radial window through row extensions

A new tile meets the old row only on the outgoing seam. Every
radial interior misses this seam, so the original window remains
available after adjoining the entire new tile.
-/

namespace GNRS.Tiles.Rails
open SimpleGraph Set Disc List Flat

variable {V : Type*} {G H : SimpleGraph V} {S T L R M L' R' : Set V}
  {d k : ℕ} {x y z x' y' : ℕ → V}

/-- Change orientation conventions on the seams, or pass to a
supergraph, without requiring equality of unused indices. -/
def adapt (A : Rails G S L R d x y) (incl : G ≤ H) (left : L = L') (right : R = R')
    (src : ∀ i ≤ d, x i = x' i) (dst : ∀ i ≤ d, y i = y' i) : Rails H S L' R' d x' y' where
  path := A.path
  left := by rw [← left]; exact A.left
  right := by rw [← right]; exact A.right
  dis := by rw [← left,← right]; exact A.dis
  first i hi := by rw [← left,← src i hi]; exact A.first _ hi
  last i hi := by rw [← right,← dst i hi]; exact A.last _ hi
  line i hi := by
    rw [← src i hi,← dst i hi]
    have a := A.line i hi
    exact ⟨a.first,a.last,a.chain.imp (fun _ _ e => incl e),a.nd⟩
  sub := A.sub
  apart := A.apart

theorem adapt_left {A : Rails G S L R d x y} (tight : A.TightL)
    (incl : G ≤ H) (left : L = L') (right : R = R')
    (src : ∀ i ≤ d, x i = x' i) (dst : ∀ i ≤ d, y i = y' i) :
    (A.adapt incl left right src dst).TightL := by
  intro i hi v m t
  rw [← src i hi]
  exact tight _ hi v m (left.symm ▸ t)

theorem adapt_right {A : Rails G S L R d x y} (tight : A.TightR)
    (incl : G ≤ H) (left : L = L') (right : R = R')
    (src : ∀ i ≤ d, x i = x' i) (dst : ∀ i ≤ d, y i = y' i) :
    (A.adapt incl left right src dst).TightR := by
  intro i hi v m t
  rw [← dst i hi]
  exact tight _ hi v m (right.symm ▸ t)

namespace Window

variable {A : Rails G S L R d x y} (W : A.Window k) (B : Rails H T R M d y z)
  (meet : S ∩ T = R) (C : Rails (G ⊔ H) (S ∪ T) L M d x z)
  (joined : ∀ i ≤ d, A.path i <+: C.path i ∧ B.path i <:+ C.path i ∧
    nodes (C.path i) = nodes (A.path i) ∪ nodes (B.path i))

/-- Extend the window while keeping all the radial lists literally. -/
def carry (W : A.Window k) (B : Rails H T R M d y z) (meet : S ∩ T = R)
    (C : Rails (G ⊔ H) (S ∪ T) L M d x z)
    (joined : ∀ i ≤ d, A.path i <+: C.path i ∧ B.path i <:+ C.path i ∧
      nodes (C.path i) = nodes (A.path i) ∪ nodes (B.path i)) : C.Window k where
  count := W.count
  block := W.block
  start := W.start
  stop := W.stop
  mid := W.mid
  ne := W.ne
  portion r hr := (W.portion r hr).trans (joined r hr).1.isInfix
  first := W.first
  last := W.last
  path r hr i :=
    let a := W.path r hr i
    ⟨a.first,a.last,a.chain.imp (fun _ _ e => .inl e),a.nd⟩
  interior r hr i := by
    intro v h
    have a := W.interior r hr i h
    refine ⟨.inl a.1,fun t => a.2 (t.imp_right fun m => ?_)⟩
    exact meet.subset ⟨a.1,B.right m⟩
  clear r hr i s hs := by
    rw [(joined s hs).2.2,Set.disjoint_union_right]
    refine ⟨W.clear _ hr i _ hs,Set.disjoint_left.mpr fun v h m => ?_⟩
    have a := W.interior r hr i h
    exact a.2 (.inr (meet.subset ⟨a.1,B.sub s hs m⟩))
  disjoint := W.disjoint

include meet in
theorem append (tight : A.TightR ∨ B.TightL) :
    ∃ (C : Rails (G ⊔ H) (S ∪ T) L M d x z) (D : C.Window k),
      (A.TightL → C.TightL) ∧ (B.TightR → C.TightR) ∧
      D.block = W.block ∧ D.start = W.start ∧ D.stop = W.stop ∧ D.mid = W.mid ∧
      ∀ i ≤ d, A.path i <+: C.path i ∧ B.path i <:+ C.path i ∧
        nodes (C.path i) = nodes (A.path i) ∪ nodes (B.path i) := by
  obtain ⟨C,l,r,h⟩ := A.append B meet tight
  exact ⟨C,W.carry B meet C h,l,r,rfl,rfl,rfl,rfl,h⟩

#print axioms carry
#print axioms append
end Window

#print axioms adapt
#print axioms adapt_left
#print axioms adapt_right

end GNRS.Tiles.Rails
