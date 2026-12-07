use std::collections::{BTreeMap, BTreeSet};

use crate::error::{AppError, AppResult, ErrorKind, Phase};
use serde::Serialize;

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub(crate) struct Location {
    line: usize,
    column: usize,
}

fn invalid(message: impl Into<String>) -> AppError {
    AppError::new(ErrorKind::VerificationFailed, Phase::Specification, message)
}

/// Match each intentional Lean admission to its declaration in the frozen generated Challenge.
pub(crate) fn check_obligations(
    source: &str,
    targets: &[String],
    diagnostics: &str,
) -> AppResult<BTreeMap<String, Location>> {
    let mut expected = BTreeMap::new();
    let mut declared = Vec::new();
    for (line_index, line) in source.lines().enumerate() {
        let Some(rest) = line.trim_start().strip_prefix("public theorem ") else {
            continue;
        };
        let name = rest
            .trim_start()
            .split([' ', '\t', ':'])
            .next()
            .unwrap_or("");
        if name.is_empty() {
            return Err(invalid("Missing theorem name in generated Challenge"));
        }
        let column = line[..line.len() - rest.trim_start().len()].chars().count();
        expected.insert((line_index + 1, column), name);
        declared.push(name);
    }
    if declared
        .iter()
        .copied()
        .ne(targets.iter().map(String::as_str))
        || declared.iter().copied().collect::<BTreeSet<_>>().len() != targets.len()
    {
        return Err(invalid(
            "Generated Challenge declarations differ from the ordered target list",
        ));
    }

    let mut admitted = BTreeMap::new();
    for diagnostic in diagnostics.lines().filter(|line| line.contains("warning:")) {
        let location = diagnostic
            .strip_prefix("/case/Challenge.lean:")
            .and_then(|line| line.strip_suffix(": warning: declaration uses `sorry`"))
            .and_then(|loc| loc.split_once(':'))
            .and_then(|(l, c)| Some((l.parse::<usize>().ok()?, c.parse::<usize>().ok()?)))
            .ok_or_else(|| invalid(format!("Unexpected Challenge warning: {diagnostic}")))?;
        let Some(&name) = expected.get(&location) else {
            return Err(invalid(format!(
                "Admission outside the expected target declarations: {diagnostic}"
            )));
        };
        let (line, column) = location;
        if admitted
            .insert(name.to_owned(), Location { line, column })
            .is_some()
        {
            return Err(invalid(format!("Repeated Challenge admission for {name}")));
        }
    }
    if let Some(name) = targets.iter().find(|name| !admitted.contains_key(*name)) {
        return Err(invalid(format!("Missing Challenge admission for {name}")));
    }
    Ok(admitted)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn admissions_follow_the_target_names_and_source_positions() {
        let source =
            "public theorem Alpha : True := by sorry\npublic theorem Beta : True := by sorry";
        let targets = vec!["Alpha".to_owned(), "Beta".to_owned()];
        let alpha = "/case/Challenge.lean:1:15: warning: declaration uses `sorry`";
        let beta = "/case/Challenge.lean:2:15: warning: declaration uses `sorry`";
        let good = format!("{beta}\n{alpha}\n");
        assert_eq!(
            check_obligations(source, &targets, &good).unwrap()["Alpha"].line,
            1
        );
        for bad in [
            good.replace(beta, alpha),
            good.replace("2:15", "2:16"),
            good.replace("1:15", "3:15"),
            good.replace("/case/", "/other/"),
            alpha.to_owned(),
            good.replace("uses `sorry`", "unexpected warning"),
        ] {
            assert!(check_obligations(source, &targets, &bad).is_err(), "{bad}");
        }
        assert!(check_obligations(source, &["Beta".into(), "Alpha".into()], &good).is_err());
    }
}
