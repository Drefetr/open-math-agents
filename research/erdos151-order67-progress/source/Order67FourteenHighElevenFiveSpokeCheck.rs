#[path = "Order67FourteenHighElevenSpokeCensus.rs"]
mod census;
use census::{run, Scope};

fn main() {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    let with_ten_seven = args.iter().any(|arg| arg == "--with-ten-seven");
    let without_ten_seven = args.iter().any(|arg| arg == "--without-ten-seven");
    assert!(!(with_ten_seven && without_ten_seven));
    let scope = if with_ten_seven {
        Scope::WithTenSeven
    } else if without_ten_seven {
        Scope::WithoutTenSeven
    } else {
        Scope::AdjacentEleven
    };
    let dump = args.iter().any(|arg| arg == "--dump");
    let expected = match scope {
        Scope::AdjacentEleven => [358, 55_848, 3_827, 1_740_891, 0],
        Scope::WithTenSeven => [178, 87_866, 64_484, 368_379_797, 51],
        Scope::WithoutTenSeven => [9, 245, 133, 229_570, 988],
        _ => unreachable!(),
    };
    assert_eq!(run(scope, dump), expected);
}
