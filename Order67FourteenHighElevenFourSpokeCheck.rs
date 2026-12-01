#[path = "Order67FourteenHighElevenSpokeCensus.rs"]
mod census;
use census::{run, Scope};

fn main() {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    let dump = args.iter().any(|arg| arg == "--dump");
    if args.iter().any(|arg| arg == "--old-leaf") {
        assert_eq!(
            run(Scope::FourSpokeOldLeaf, dump),
            [527, 116_095, 629, 586_633, 0]
        );
    } else {
        run(Scope::FourSpokeNoLeaf, dump);
    }
}
