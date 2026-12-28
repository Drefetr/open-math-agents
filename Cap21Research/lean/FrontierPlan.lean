import LiveModel
import Limit21

/-! A score threshold divides the deletion bill into early supply and
    pending demand. All credits below use integers, in doubled units. -/
namespace Erdos151.Cap21.Limit.Frontier
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)

def due (H l B : ℤ) : ℤ := max 0 (l - (H-2*B)/3)

def balance (H q e B : ℤ) : ℤ :=
  if H < 3*e+2*B then 16+2*e-q else -due H (q-8) B

def ask (H q g b : ℤ) (u : Label) : ℤ :=
  if u.onSet = 1 then due H (q-g-u.link+u.extra) b else 0

abbrev P := atOrder 177

def rates : List (ℤ × ℕ) := [⟨16,135997⟩,⟨17,69907⟩,⟨18,277569⟩,⟨19,41518⟩,⟨20,441074⟩,⟨21,100829⟩,⟨22,380863⟩,⟨23,161040⟩,⟨25,74140⟩,⟨26,103972⟩,⟨28,62597⟩,⟨29,298899⟩,⟨30,235801⟩,⟨31,193855⟩,⟨32,160299⟩,⟨33,134134⟩,⟨34,125156⟩,⟨35,97303⟩,⟨36,88911⟩,⟨37,85802⟩,⟨38,83137⟩]

def offer : Offer :=
  ⟨⟨7063957,-1437386,-6590707,28597,9764928,115638,109051,113424,0,0,0,
    [⟨-19,1024046,0,0,0⟩,⟨-18,817048,0,0,0⟩,⟨-17,1186879,0,0,0⟩,⟨-16,547684,0,0,0⟩,⟨-15,1015410,0,0,0⟩,⟨-14,697569,0,0,0⟩,⟨-13,939079,0,0,0⟩,⟨-12,427416,0,0,0⟩,⟨-11,1104698,0,0,0⟩,⟨-10,245726,0,0,0⟩,⟨-9,786919,0,0,0⟩,⟨-7,445631,0,0,0⟩,⟨-1,0,485199,0,0⟩,⟨0,0,110843,0,0⟩,⟨1,0,344526,0,0⟩,⟨2,0,569744,0,0⟩,⟨3,0,569036,0,0⟩]⟩,15194633,0,fun _ => 0⟩

def limits : Erdos151.Cap19.Bounds := ⟨72130950,5247746,86509526,-2987911,0,0⟩

def bonus : ℤ := 23275647*19 + 5275264*60

def income (rs : List (ℤ × ℕ)) (q e B : ℤ) :=
  (rs.map fun t => 2*(t.2:ℤ)*balance t.1 q e B).sum

def debit (rs : List (ℤ × ℕ)) (q g b : ℤ) (u : Label) :=
  (rs.map fun t => 2*(t.2:ℤ)*ask t.1 q g b u).sum

def final (e : ℤ) := 5275264*(8+e) + 5275264*e

def credit (q g b : ℤ) (u : Label) :=
  23275647*u.onSet + 5275264*(2*u.onSet+u.extra-u.link) -
    2*6412125*max 0 (7-g) - debit rates q g b u

def reward (x : CutRow) (d : ℤ) (u : Label) :=
  credit x.q (marked x d u.loss) ((x.b:ℤ)-u.loss) u - 15194633*u.loss

def get (table i : ℕ) : ℤ := (((table >>> (46*i)) % 2^46 : ℕ) : ℤ) - 2^45

def lines := 0x1fffe9c0db927fffa8b899edfffea9b71647fffac18783dfffeb70caba7fffaf63649dfffec40e7947fffb29cdcb5fffed0d86c67fffb5c85e2dfffedd6a8507fffb8e26b5dfffee9a8d5e7fffbbeb0445fffef5af4c47fffbee5a68dffff017de827fffc1d25235ffff0d14a987fffc4b1073dffff18739067fffc781c5a5ffff239a9cc7fffca480b15ffff2ea5bbe7fffcd03d78dffff39790087fffcfae2fbdffff43f87d67fffd2401855ffff4e084547fffd4b99155ffff57c44567fffd72513b5ffff61645847fffd9829f75ffff6ab0a367fffdbd23495ffff73e10147fffde13d315ffff7cbd9767fffe0477af5ffff857e404
def idle := 0x1ffffa68c70c7fffe9a31c31ffffa68c70c7fffe9a31c31ffffa68c70c7fffe9a31c31ffffa68c70c7fffe9a31c31ffffa68c70c7fffe9a31b79ffffa68c6b07fffe998a111ffffa6389d87fffe97cb261ffffa5acf587fffe952cd11ffffa4e97307fffe91af121ffffa3ee1607fffe8d51e91ffffa2bade87fffe8815561ffffa14fcc87fffe8231339ffff9fc8cd47fffe7ba5819ffff9e09f387fffe74028b1ffff9bf75207fffe6ad89b1ffff9974fb87fffe6027b19ffff969edd47fffe54975e1ffff93acd1c7fffe4827a09ffff9066fe87fffe3ad8791ffff8d053e07fffe2ca9e79ffff894fb5c7fffe1d9bec1ffff857e404
def costs := 0x7fffd9a0ccd1ffff66833347fffd7a754c9ffff6b8b1737fffd9a0ccd1ffff5e9d5327fffdae2c5cdffff563f9877fffd8e94dc5ffff70691747fffd9a0ccd1ffff5e9d5327fffdae2c5cdffff563f9877fffd8e94dc5ffff70691747fffd34aa015ffff5b477c67fffda24022dffff75471757fffd965157dffff5e8040d7fffdaa70e79ffff563f9877fffd8e20931ffff6fa41dd7fffd34aa015ffff5b477c67fffda24022dffff74821de7fffcfae2fbdffff52639757fffd813d815ffff6d6e08c7fffde58077dffff63f4f197fffd73fdb45ffff68fcd997fffd570f68dffff62075517fffdb812f61ffff4d23d8e7fffd6b2f08dffff670f3907fffdcc3285dffff39790087fffd498e5d5ffff5fd3a627fffdb05c73dffff77eaa187fffcd03d78dffff3eb8bef7fffd5dadfd5ffff64db8a17fffdc3d4741ffff7cc8a197fffd87fa54dffff5b2d4437fffd9c19f4dffff53ec9f67fffd80d4b0dffff6c0e6537fffd2ff4845ffff592c5dd7fffd94f450dffff71164927fffcd03d78dffff513cdf87fffd78d1175ffff6a44f827fffdd878b45ffff2ea5bbe7fffce5e4021ffff567c9df7fffd8cf0a71ffff6f4cdc17fffdebf0b49ffff29202c57fffcd03d78dffff3eb8bef7fffd6e1217dffff68440db7fffdd0ab709ffff7fda2d37fffd7b398d5ffff58b06f67fffd8f592d5ffff51be6c97fffd77c0b75ffff68de3357fffd27f0099ffff56fe2b07fffd8be0575ffff6de61b57fffcba96ef9ffff4f65a4b7fffd70f7a5dffff67fffdd7fffdcbb7fd1ffff29202c57fffcd03d78dffff54a56327fffd851745dffff6d07e1c7fffddfd78cdffff239a9cc7fffcba96ef9ffff39790087fffd6794865ffff664db567fffdc83f16dffff7cd3e347fffc781c5a5ffff29202c57fffcd03d78dffff3eb8bef7fffd7bb4265ffff6b559957fffddbb7171ffff81b1e357fffd67ccbb9ffff547108d7fffd7ccbb55ffff4e5dbc07fffd66c31d1ffff643ad557fffd1e8faedffff53c75e57fffd7bc216dffff6942bd57fffca480b15ffff4d0d8e07fffd641c731ffff63f86db7fffdb92a955ffff239a9cc7fffcba96ef9ffff52773057fffd791b6cdffff690055b7fffdcd4a251ffff1e071697fffca480b15ffff340f5e37fffd5edbbb1ffff634ec337fffdb820e69ffff785a6d37fffc61ce419ffff239a9cc7fffcba96ef9ffff39790087fffd73dab4dffff6856a727fffdcc40765ffff7d386d47fffc4b1073dffff1e071697fffca480b15ffff340f5e37fffcfae2fbdffff61fe9537fffdb57a2c5ffff77ee1da7fffe0859b55ffff54b37077fffd3d27389ffff59f32ee7fffd2780af5ffff54b37077fffd7ccbb55ffff43f61247fffd3d27389ffff59f32ee7fffd90eb555ffff239a9cc7fffd25ee875ffff54b37077fffd7ccbb55ffff6942bd57fffc781c5a5ffff29202c57fffd3b95109ffff59f32ee7fffd90eb555ffff6e4aa557fffc61ce419ffff239a9cc7fffcba96ef9ffff544ee677fffd7ccbb55ffff6942bd57fffdcd4a251ffff12c41cf7fffc781c5a5ffff29202c57fffcd03d78dffff598ea4e7fffd90eb555ffff6e4aa147fffde169b4dffff0d14a987fffc61ce419ffff239a9cc7fffcba96ef9ffff39790087fffd7b398d5ffff6942b947fffdcd4a14dffff7d386d47fffc1d25235ffff12c41cf7fffc781c5a5ffff29202c57fffcd03d78dffff3eb8bef7fffd8f592d5ffff6e4a9d37fffde0c2151ffff82166d57fffd3d27389ffff49e02bd7fffd52cdc1dffff445a9c47fffd3d27389ffff59f32ee7fffcfb5432dffff49e02bd7fffd52cdc1dffff5f32ed57fffc781c5a5ffff445a9c47fffd3d27389ffff59f32ee7fffd90eb555ffff18739067fffc8e6a731ffff49e02bd7fffd52cdc1dffff5f32ed57fffda50af55ffff12c41cf7fffc781c5a5ffff29202c57fffd3d27389ffff59f32ee7fffd90eb555ffff6e4aa557fffc3452a61ffff18739067fffc8e6a731ffff2ea5bbe7fffd52cdc1dffff5f32ed57fffda50af55ffff73528947fffc1d25235ffff12c41cf7fffc781c5a5ffff29202c57fffcd03d78dffff59f32ee7fffd90eb555ffff6e4aa147fffde169b4dffff017de827fffc3452a61ffff18739067fffc8e6a731ffff2ea5bbe7fffce5e4021ffff5f32ed57fffda50ae51ffff73528537fffdf4e1b51fffefb969a37fffc1d25235ffff12c41cf7fffc781c5a5ffff29202c57fffcd03d78dffff3eb8bef7fffd90eb555ffff6e4a9d37fffde0c2151ffff82166d57fffd2780af5ffff445a9c47fffd3d27389ffff3ed50cb7fffd2780af5ffff54b37077fffce5061a1ffff445a9c47fffd3d27389ffff59f32ee7fffc61ce419ffff3ed50cb7fffd2780af5ffff54b37077fffd7ccbb55ffff12c41cf7fffc781c5a5ffff445a9c47fffd3d27389ffff59f32ee7fffd90eb555ffff0d14a987fffc61ce419ffff239a9cc7fffd2780af5ffff54b37077fffd7ccbb55ffff6942bd57fffc1d25235ffff12c41cf7fffc781c5a5ffff29202c57fffd3d27389ffff59f32ee7fffd90eb555ffff6e4aa557fffc05f7a09ffff0d14a987fffc61ce419ffff239a9cc7fffcba96ef9ffff54b37077fffd7ccbb55ffff6942bd57fffdcd4a251fffefb969a37fffc1d25235ffff12c41cf7fffc781c5a5ffff29202c57fffcd03d78dffff59f32ee7fffd90eb555ffff6e4aa147fffde169b4dfffef5af4c47fffc05f7a09ffff0d14a987fffc61ce419ffff239a9cc7fffcba96ef9ffff39790087fffd7ccbb55ffff6942b947fffdcd4a14dffff7d386d47fffbbeb0445fffefb969a37fffc1d25235ffff12c41cf7fffc781c5a5ffff29202c57fffcd03d78dffff3eb8bef7fffd90eb555ffff6e4a9d37fffde0c2151ffff82166d57fffd116a711ffff3ed50cb7fffd2780af5ffff39418687fffd116a711ffff4f49ce27fffcceb8015ffff3ed50cb7fffd2780af5ffff54b37077fffc4b1073dffff39418687fffd116a711ffff4f49ce27fffd67ccbb9ffff0d14a987fffc61ce419ffff3ed50cb7fffd2780af5ffff54b37077fffd7ccbb55ffff074948d7fffc4b1073dffff1e071697fffd116a711ffff4f49ce27fffd67ccbb9ffff643ad557fffc05f7a09ffff0d14a987fffc61ce419ffff239a9cc7fffd2780af5ffff54b37077fffd7ccbb55ffff6942bd57fffbee5a68dffff074948d7fffc4b1073dffff1e071697fffca480b15ffff4f49ce27fffd67ccbb9ffff643ad557fffdb92a851fffef5af4c47fffc05f7a09ffff0d14a987fffc61ce419ffff239a9cc7fffcba96ef9ffff54b37077fffd7ccbb55ffff6942bd57fffdcd4a14dfffeefac1117fffbee5a68dffff074948d7fffc4b1073dffff1e071697fffca480b15ffff340f5e37fffd67ccbb9ffff643ad557fffdb92a851ffff78308547fffba6a3579fffef5af4c47fffc05f7a09ffff0d14a987fffc61ce419ffff239a9cc7fffcba96ef9ffff39790087fffd7ccbb55ffff6942b947fffdcd4a14dffff7d0e8557fffb8e26b5dfffeefac1117fffbee5a68dffff074948d7fffc4b1073dffff1e071697fffca480b15ffff340f5e37fffcfae2fbdffff643ad557fffdb92a74dffff78308547fffe077a3b1ffff3ed50cb7fffce5061a1ffff445a9c47fffcceb8015ffff3ed50cb7fffd2780af5ffff2dfe8ce7fffce5061a1ffff445a9c47fffd3d27389ffff0d14a987fffcceb8015ffff3ed50cb7fffd2780af5ffff54b37077fffc1d25235ffff12c41cf7fffce5061a1ffff445a9c47fffd3d27389ffff59f32ee7fffc05f7a09ffff0d14a987fffc61ce419ffff3ed50cb7fffd2780af5ffff54b37077fffd7ccbb55fffefb969a37fffc1d25235ffff12c41cf7fffc781c5a5ffff445a9c47fffd3d27389ffff59f32ee7fffd90eb555fffef5af4c47fffc05f7a09ffff0d14a987fffc61ce419ffff239a9cc7fffd2780af5ffff54b37077fffd7ccbb55ffff6942b947fffbbeb0445fffefb969a37fffc1d25235ffff12c41cf7fffc781c5a5ffff29202c57fffd3d27389ffff59f32ee7fffd90eb555ffff6e4a9d37fffba6a3579fffef5af4c47fffc05f7a09ffff0d14a987fffc61ce419ffff239a9cc7fffcba96ef9ffff54b37077fffd7ccbb55ffff6942b947fffdcca2751fffee389ad77fffbbeb0445fffefb969a37fffc1d25235ffff12c41cf7fffc781c5a5ffff29202c57fffcd03d78dffff59f32ee7fffd90eb555ffff6e4a9d37fffde01a755fffedd6a8507fffba6a3579fffef5af4c47fffc05f7a09ffff0d14a987fffc61ce419ffff239a9cc7fffcba96ef9ffff39790087fffd7ccbb55ffff6942b947fffdcca2751ffff7cd6a6c7fffb5c85e2dfffee389ad77fffbbeb0445fffefb969a37fffc1d25235ffff12c41cf7fffc781c5a5ffff29202c57fffcd03d78dffff3eb8bef7fffd90eb555ffff6e4a9d37fffde01a755ffff81a6b03

def value (q r b : ℕ) := get costs (560-(22-q)*(23-q)*(24-q)/6+r*(45-2*q-r)/2+b)

def side :=
  (interval 0 21).all fun i => (interval 0 21).all fun j =>
    decide (P.line offer.b 35 true i + P.line offer.b 35 true j ≤ get lines (i+j)) &&
    (interval (i+j) 42).all fun t =>
      decide (P.line offer.b 35 false i + P.line offer.b 35 false j ≤ get idle t)

def check (q r b g : ℕ) :=
  let ok := fun v j e => decide (get lines (r+2*b+g) + credit q g b ⟨0,v,j,e⟩ ≤ value q r b)
  ok 0 0 0 && (decide (3 < b ∨ g < 7) ||
    (interval 0 1).all fun j => (interval 0 2).all fun e =>
      !decide (8+e ≤ g+j ∧ g+j ≤ q ∧ 3*e+2*b ≤ 6) || ok 1 j e)

def tagTest (q : ℕ) :=
  (interval 0 (21-q)).all fun r =>
    (interval 0 (21-q-r)).all fun b => (interval 0 q).all fun g => check q r b g

def offTest (m : ℕ) :=
  (rows P false m).all fun x =>
    decide (P.host offer.b 94 x + get idle x.width.toNat ≤ limits.idle)

def stayTest (m : ℕ) :=
  (rows P true m).all fun x => (interval x.h x.b).all fun b =>
    decide (P.stay offer.b (-20) x + value x.q x.r b - 15194633*((x.b:ℤ)-b) ≤ limits.stay)

theorem totals : P.total limits 94 35 = 4205779123 ∧
    P.target offer.b 94 35 (-20) + bonus = 4211405765 := by decide +kernel

#print axioms totals
end Erdos151.Cap21.Limit.Frontier
