"""Compose the physical writer, its source index table and the independent reader."""

from pathlib import Path

from soundness.decoding.read_certificate import check_complete_readback
from soundness.decoding.read_written import augment
from soundness.decoding.writer_rows import producer_fragment
from soundness.levels.check_rust import replace_once
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def general_fragment(compiler):
    return (
        producer_fragment(compiler)
        + "\n"
        + (HERE / "general_writer.rs.in").read_text(encoding="utf8")
    )


def check(verus, compiler, out, complete):
    prefix, close = complete.rsplit("\n}", 1)
    module = (
        augment(prefix, compiler) + "\n" + general_fragment(compiler) + "\n}" + close
    )
    verify_case(verus, out, "general_writer", module)
    # A fully correct producer and trailer can still be wired together incorrectly.
    # Keep the statement we promise the caller and append one unconsumed byte.
    bad = replace_once(
        module,
        "Ok(write_from_owner_rows(&s.nodes,a,c,&s.by_handle,s.count,Ghost(plan)))",
        """let mut bytes=write_from_owner_rows(&s.nodes,a,c,&s.by_handle,s.count,Ghost(plan));
    bytes.push(0u8);
    Ok(bytes)""",
    )
    verify_case(
        verus,
        out,
        "return_trailing_byte",
        bad,
        "error: postcondition not satisfied",
        function="encode_general_certificate",
    )
    check_complete_readback(verus, out / "readback", module)
