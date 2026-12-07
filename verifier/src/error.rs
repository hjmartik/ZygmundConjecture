use std::fmt;
use std::path::PathBuf;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    Cli,
    InputValidation,
    PlatformPreflight,
    Provisioning,
    SandboxPreflight,
    Controls,
    Specification,
    ProductionBuild,
    ExamplesBuild,
    PublicInterface,
    SolutionAxioms,
    OrdinaryReplay,
    Export,
    Comparison,
    ReferenceComparison,
    Finalization,
}

impl Phase {
    pub fn as_str(self) -> &'static str {
        match self {
            Phase::Cli => "cli",
            Phase::InputValidation => "input-validation",
            Phase::PlatformPreflight => "platform-preflight",
            Phase::Provisioning => "provisioning",
            Phase::SandboxPreflight => "sandbox-preflight",
            Phase::Controls => "controls",
            Phase::Specification => "specification",
            Phase::ProductionBuild => "production-build",
            Phase::ExamplesBuild => "examples-build",
            Phase::PublicInterface => "public-interface",
            Phase::SolutionAxioms => "solution-axioms",
            Phase::OrdinaryReplay => "ordinary-replay",
            Phase::Export => "export",
            Phase::Comparison => "comparison",
            Phase::ReferenceComparison => "reference-comparison",
            Phase::Finalization => "finalization",
        }
    }

    pub fn display_name(self) -> &'static str {
        match self {
            Phase::Cli => "command-line invocation",
            Phase::InputValidation => "input validation",
            Phase::PlatformPreflight => "platform preflight",
            Phase::Provisioning => "dependency setup",
            Phase::SandboxPreflight => "sandbox preflight",
            Phase::Controls => "checker controls",
            Phase::Specification => "specification build and fingerprints",
            Phase::ProductionBuild => "production proof build",
            Phase::ExamplesBuild => "optional example build",
            Phase::PublicInterface => "public interface check",
            Phase::SolutionAxioms => "solution compile and axioms",
            Phase::OrdinaryReplay => "ordinary kernel replay",
            Phase::Export => "export generation",
            Phase::Comparison => "independent comparison",
            Phase::ReferenceComparison => "published reference comparison",
            Phase::Finalization => "final receipt",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrorKind {
    InvalidInvocation,
    InputInvalid,
    UnsupportedPlatform,
    MissingPrerequisite,
    DownloadsRequired,
    SandboxFailed,
    ProvisionFailed,
    ControlFailed,
    VerificationFailed,
    Timeout,
    Interrupted,
    ReferenceMismatch,
    UnsafeDestination,
    Io,
}

impl ErrorKind {
    pub fn exit_code(self) -> i32 {
        match self {
            ErrorKind::InvalidInvocation => 2,
            _ => 1,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            ErrorKind::InvalidInvocation => "invalid_invocation",
            ErrorKind::InputInvalid => "input_invalid",
            ErrorKind::UnsupportedPlatform => "unsupported_platform",
            ErrorKind::MissingPrerequisite => "missing_prerequisite",
            ErrorKind::DownloadsRequired => "downloads_required",
            ErrorKind::SandboxFailed => "sandbox_failed",
            ErrorKind::ProvisionFailed => "provision_failed",
            ErrorKind::ControlFailed => "control_failed",
            ErrorKind::VerificationFailed => "verification_failed",
            ErrorKind::Timeout => "timeout",
            ErrorKind::Interrupted => "interrupted",
            ErrorKind::ReferenceMismatch => "reference_mismatch",
            ErrorKind::UnsafeDestination => "unsafe_destination",
            ErrorKind::Io => "io",
        }
    }
}

#[derive(Debug, Clone)]
pub struct AppError {
    pub kind: ErrorKind,
    pub phase: Phase,
    pub message: String,
    pub log_path: Option<PathBuf>,
    pub hint: Option<String>,
}

impl AppError {
    pub fn new(kind: ErrorKind, phase: Phase, message: impl Into<String>) -> Self {
        Self {
            kind,
            phase,
            message: message.into(),
            log_path: None,
            hint: None,
        }
    }

    pub fn cli(message: impl Into<String>) -> Self {
        Self::new(ErrorKind::InvalidInvocation, Phase::Cli, message)
    }

    pub fn input(message: impl Into<String>) -> Self {
        Self::new(ErrorKind::InputInvalid, Phase::InputValidation, message)
    }

    pub fn io(phase: Phase, context: impl Into<String>, err: std::io::Error) -> Self {
        Self::new(ErrorKind::Io, phase, format!("{}: {}", context.into(), err))
    }

    pub fn with_log(mut self, path: impl Into<PathBuf>) -> Self {
        self.log_path = Some(path.into());
        self
    }

    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into());
        self
    }

    pub fn with_phase(mut self, phase: Phase) -> Self {
        self.phase = phase;
        self
    }

    pub fn exit_code(&self) -> i32 {
        self.kind.exit_code()
    }
}

impl fmt::Display for AppError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}", self.phase.display_name(), self.message)?;
        if let Some(ref log) = self.log_path {
            write!(f, "\n  log: {}", log.display())?;
        }
        if let Some(ref hint) = self.hint {
            write!(f, "\n  next: {}", hint)?;
        }
        Ok(())
    }
}

impl std::error::Error for AppError {}

pub type AppResult<T> = Result<T, AppError>;
