import Proofs.Combinatorics.GNRSChannelRingClose
import Proofs.Combinatorics.GNRSChannelAnnulusBase

/-!
# A channel around a ring of tiles

The radial paths all come from one tile. They avoid its seams,
so that attaching the remaining tiles cannot meet their interiors.
The new wheels keep every selected block in full, using the last
one for the return around the ring.
-/

namespace GNRS.Tiles.Rails
open SimpleGraph Set Disc List Flat

variable {V : Type*} {G H : SimpleGraph V} {S T L R : Set V} {d r s k : ℕ}
  {x y : ℕ → V}

/-- A run of k whole blocks on each rail, together with their
intervening radial paths. -/
structure Window (A : Rails G S L R d x y) (k : ℕ) where
  count : 4 ≤ k
  block : ℕ → Fin k → List V
  start : ℕ → Fin k → V
  stop : ℕ → Fin k → V
  mid : ℕ → Fin k → List V
  ne : ∀ r ≤ d, ∀ i, block r i ≠ []
  portion : ∀ r ≤ d, (finRange k).flatMap (block r) <:+: A.path r
  first : ∀ r < d, ∀ i, start r i ∈ block r i
  last : ∀ r < d, ∀ i, stop r i ∈ block (r+1) i
  path : ∀ r < d, ∀ i, Line G (start r i) (stop r i)
    (Depth.segment (start r i) (mid r i) (stop r i))
  interior : ∀ r < d, ∀ i, nodes (mid r i) ⊆ S \ (L ∪ R)
  clear : ∀ r < d, ∀ i, ∀ s ≤ d, Disjoint (nodes (mid r i)) (nodes (A.path s))
  disjoint : ∀ r < d, ∀ s < d, ∀ i j, r ≠ s ∨ i ≠ j →
    Disjoint (nodes (mid r i)) (nodes (mid s j))

variable {A : Rails G S L R d x y} (W : A.Window k) (B : Rails H T R L d y x)

/-- Every new wheel has exactly the two identified rail paths,
read in their prescribed order up to rotation. -/
theorem Window.close (meet : S ∩ T = L ∪ R)
    (l : B.TightR ∨ A.TightL) (r' : A.TightR ∨ B.TightL) :
    ∃ C : Channel (G ⊔ H) k d,
      C.start = W.start ∧ C.stop = W.stop ∧ C.mid = W.mid ∧
      C.band 0 d ⊆ S ∪ T ∧
      ∀ r ≤ d, nodes (C.wheel r).rim = nodes (A.path r) ∪ nodes (B.path r) ∧
        (∀ i, W.block r i <+: (C.wheel r).block i) ∧
        ∃ Z, B.path r = y r :: (Z ++ [x r]) ∧ (A.path r ++ Z) ~r (C.wheel r).rim := by
  have step (r) (hr : r ≤ d) := close_paths (A.line r hr) (B.line r hr) (A.diff hr)
    (fun _ m n => (A.touch B meet l r' hr hr m n).2) W.count (W.ne r hr) (W.portion r hr)
  have : Nonempty (Wheel (G ⊔ H) k) := ⟨(step 0 (Nat.zero_le d)).choose⟩
  choose! wheel eq keep using step
  have apart (r) (hr : r ≤ d) (s) (hs : s ≤ d) (ne : r ≠ s) :
      Disjoint (nodes (wheel r).rim) (nodes (wheel s).rim) := by
    rw [eq r hr,eq s hs]
    exact A.disjoint B meet l r' hr hs ne
  have clear (r) (hr : r < d) (i) (s) (hs : s ≤ d) :
      Disjoint (nodes (W.mid r i)) (nodes (wheel s).rim) := by
    rw [eq s hs,Set.disjoint_union_right]
    refine ⟨W.clear r hr i s hs,Set.disjoint_left.mpr fun z h t => ?_⟩
    have v := W.interior r hr i h
    exact v.2 (meet.subset ⟨v.1,B.sub s hs t⟩)

  let C : Channel (G ⊔ H) k d :=
    { wheel := wheel
      start := W.start
      stop := W.stop
      mid := W.mid
      apart := apart
      first := fun r hr i => ((keep r hr.le).1 i).subset (W.first r hr i)
      last := fun r hr i => ((keep (r+1) hr).1 i).subset (W.last r hr i)
      path := fun r hr i =>
        let p := W.path r hr i
        ⟨p.first,p.last,p.chain.imp (fun _ _ e => .inl e),p.nd⟩
      clear := clear
      disjoint := W.disjoint }
  refine ⟨C,rfl,rfl,rfl,?_,fun r hr => ⟨eq r hr,keep r hr⟩⟩
  rintro z (⟨r,_,hr,m⟩|⟨r,_,hr,i,m⟩)
  · have t : z ∈ nodes (wheel r).rim := m
    rw [eq r (by omega)] at t
    exact t.imp (fun p => A.sub r (by omega) p) (fun p => B.sub r (by omega) p)
  exact .inl (W.interior r (by omega) i m).1

#print axioms Window
#print axioms Window.close

end GNRS.Tiles.Rails
