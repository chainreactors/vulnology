package palette;

import org.apache.struts.action.ActionErrors;
import org.apache.struts.action.ActionMapping;
import javax.servlet.http.HttpServletRequest;

public class TonalDynamic extends org.apache.struts.validator.DynaValidatorForm {
    @Override
    public ActionErrors validate(ActionMapping mapping, HttpServletRequest request) {
        super.validate(mapping, request);
        return null;
    }
}
