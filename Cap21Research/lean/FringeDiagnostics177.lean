import FringeProfiles
import FirstSmall177

/-! The first and last states can be whole while the number of
    broad-only survivors remains strictly between one and two. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Layers (Branch)
open Erdos151.PriceCheck.Paired.Live.Fork (Support)

theorem firstLive_rejects (b : Branch) (f : Support) (h : ℕ) (sharp : Bool) :
    ¬ jointFringe b f h 177 64 FirstLive177Hosts FirstLive177Entries sharp := by
  rintro ⟨_,eq⟩
  rw [firstLive177.2.2.1] at eq
  dsimp only at eq
  omega

theorem firstFringe_rejects (b : Branch) (f : Support) (h : ℕ) (sharp : Bool) :
    ¬ jointFringe b f h 177 8 FirstFringe177Hosts FirstFringe177Entries sharp := by
  rintro ⟨_,eq⟩
  rw [firstFringe177.2.2.1] at eq
  dsimp only at eq
  omega

theorem firstBare_survives (sharp : Bool) :
    jointFringe ⟨3,3⟩ ⟨false,false⟩ 0 177 16 FirstBare177Hosts FirstBare177Entries sharp := by
  exact ⟨firstBare177.1.all sharp,by rw [firstBare177.2.2.1]; decide⟩

#print axioms firstLive_rejects
#print axioms firstFringe_rejects
#print axioms firstBare_survives
end Erdos151.Cap21.Limit.LiveCell
