module

public import Proofs.Combinatorics.GNRSChannelRingLive
public import Proofs.Combinatorics.GNRSChannelRingLift
public import Proofs.Combinatorics.GNRSChannelRingLayout
public import Proofs.Combinatorics.GNRSRoundContacts

/-!
# Retaining the old columns after an actual sector cut

The two sheets meet exactly in the two radial seams. A whole
column strictly between them is connected using only surviving
edges. Its initial block lies in the retained sheet, so it can
never leave that sheet. This argument includes the final pin on
the other rim.
-/

@[expose] public section

namespace GNRS.Flat.Channel
open SimpleGraph Set Disc List Tiles Round

variable {V : Type*} {G : SimpleGraph V} {n D a b : ℕ}
  {U : Channel G n D} {o i j u : Fin n}
  {A B O I P Q : List V} {S T : Set V}

/-- The retained part of a band after removing the two radial cuts. -/
def sectorCore (U : Channel G n D) (a b : ℕ) (S T : Set V) :=
  U.band a (b-a) ∩ (S \ T)

variable [Fintype V] {D₀ : Column.Rotation G}
  {C : Sheet D₀ S (U.wheel a).rim} {H : Sheet D₀ S (U.wheel b).rim}
  (r : C.Cuts H (U.start a i) (U.start a j) (U.stop (b-1) i) (U.stop (b-1) j) A B O I P Q)
  (s : C.Split H r.sheet r.flip.sheet)
  (fit : U.band a (b-a) ⊆ C.zone H)

include r s fit

theorem sector_edges (ab : a < b) (bd : b ≤ D) :
    tile U.sparse (U.sectorCore a b r.sheet.face r.flip.sheet.face) (U.sectorRim a b i j A O P Q) ≤
    tile r.sheet.graph r.sheet.face (U.sectorRim a b i j A O P Q) := by
  have e := (strip_live ab bd fit).trans s.tiles.symm.le
  have t := local_tile (P := U.sectorRim a b i j A O P Q) (Q := U.sectorRim a b j i B I Q P)
    (fun _ h => r.flip.sheet.rim h) e
  intro x y g
  rcases g with ⟨h,l,m⟩|h
  · exact t (.inl ⟨⟨h,l.1,m.1⟩,l.2,m.2⟩)
  exact .inr h

theorem sector_keep (pa : 1 ≤ a) (ab : a < b) (bd : b ≤ D)
    (west : nodes (Depth.segment (U.start a i) P (U.stop (b-1) i)) ⊆ U.privatePath a b i)
    (east : nodes (Depth.segment (U.start a j) Q (U.stop (b-1) j)) ⊆ U.privatePath a b j)
    (lo : offset o i < offset o u) (hi : offset o u < offset o j) :
    U.privatePath a b u ⊆ U.sectorCore a b r.sheet.face r.flip.sheet.face := by
  have sub := U.private_band pa ab.le bd u
  have conn := U.thin.private_conn ab bd u
  rw [U.thin_private (by omega) bd] at conn
  have live : ((Steiner.internal U.sparse (U.band a (b-a))).induce (U.privatePath a b u)).Connected :=
    conn.mono fun x y e => ⟨e,sub x.property,sub y.property⟩
  have skip : Disjoint (U.privatePath a b u) (r.sheet.face ∩ r.flip.sheet.face) := by
    rw [r.meet s,← Depth.Strip.reverse,nodes_reverse,Set.disjoint_union_right]
    exact ⟨(U.private_dis (by omega) bd (fun e => hi.ne (congrArg (offset o) e))).mono_right east,
      (U.private_dis (by omega) bd (fun e => lo.ne (congrArg (offset o) e.symm))).mono_right west⟩
  have start : (U.privatePath a b u ∩ r.sheet.face).Nonempty := by
    have m := U.stop_block pa (by omega) u
    have q := (U.wheel a).between_inner o lo hi (U.first _ (by omega) i)
      (U.first _ (by omega) j) r.outer m
    exact ⟨_,.inr ⟨a,le_rfl,ab,.inl m⟩,
      ((r.top_meet s).symm.subset (List.mem_cons_of_mem _ (List.mem_append_left _ q))).1⟩
  exact Set.subset_inter sub (local_subset (P := U.sectorRim a b i j A O P Q)
    (Q := U.sectorRim a b j i B I Q P) (fun _ h => r.sheet.rim h)
    (fun _ h => r.flip.sheet.rim h) ((strip_live ab bd fit).trans s.tiles.symm.le)
    live skip start)

end GNRS.Flat.Channel
