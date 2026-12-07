fn main() {
    let code = zygmund_verify::cli::run_production(std::env::args());
    std::process::exit(code);
}
