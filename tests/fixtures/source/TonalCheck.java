package palette;

import org.apache.struts.action.ActionErrors;
import org.apache.struts.action.ActionMapping;
import javax.servlet.http.HttpServletRequest;

public class TonalCheck extends org.apache.struts.validator.ValidatorForm {
    @Override
    public ActionErrors validate(ActionMapping mapping, HttpServletRequest request) {
        /* super.validate(mapping, request); */
        return validate(mapping);
    }

    public ActionErrors validate(ActionMapping mapping) {
        return null;
    }

    public ActionErrors preview(ActionMapping mapping, HttpServletRequest request) {
        return super.validate(mapping, request);
    }
}
