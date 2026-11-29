use std::{fs, path::Path, process::Command};

fn assert_replay(binary: &str, topic: &str) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let archive = root.join("results").join(topic).join("replay.json");
    let expected = fs::read(&archive)
        .unwrap_or_else(|err| panic!("could not read {}: {err}", archive.display()));
    let output = Command::new(binary)
        .current_dir(root)
        .output()
        .unwrap_or_else(|err| panic!("could not run {binary}: {err}"));

    assert!(
        output.status.success(),
        "{topic}: exited with {}: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        output.stderr.is_empty(),
        "{topic}: unexpected stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );

    // Compare the raw bytes, including whitespace and the final newline.
    if output.stdout != expected {
        let offset = output
            .stdout
            .iter()
            .zip(&expected)
            .position(|(actual, expected)| actual != expected)
            .unwrap_or_else(|| output.stdout.len().min(expected.len()));
        panic!(
            "{topic}: stdout differs from {} at byte offset {offset} (actual length {}, expected {})",
            archive.display(),
            output.stdout.len(),
            expected.len()
        );
    }
}

macro_rules! replay_tests {
    ($($name:ident => $topic:literal),+ $(,)?) => {
        $(
            #[test]
            fn $name() {
                assert_replay(env!(concat!("CARGO_BIN_EXE_verify-", $topic)), $topic);
            }
        )+
    };
}

// Only stdout-only verifiers whose archived replay.json matches byte for byte.
replay_tests! {
    coalescence_envelope => "coalescence-envelope",
    coalescence_height => "coalescence-height",
    digit_block_rank => "digit-block-rank",
    first_passage => "first-passage",
    graph_rank_orientation => "graph-rank-orientation",
    inverse_basin_audit => "inverse-basin-audit",
    inverse_fibre_growth => "inverse-fibre-growth",
    quadratic_valuation_rank => "quadratic-valuation-rank",
    real_shadow => "real-shadow",
    tower_deposits => "tower-deposits",
    valuation_graph_rank => "valuation-graph-rank",
}
